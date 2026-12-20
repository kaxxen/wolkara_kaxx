#include "DebuggerArena.h"
#include "HostDiagnostics.h"
#include <TargetConditionals.h>
#include <errno.h>
#include <setjmp.h>
#include <signal.h>
#include <string.h>
#include <stdint.h>
#include <mach/mach.h>
#include <sys/mman.h>
#include <unistd.h>
#include <libkern/OSCacheControl.h>

// The trap means something only on a device.
#if defined(__aarch64__) && TARGET_OS_IOS && !TARGET_OS_SIMULATOR
#define DA_PROTOCOL 1
#else
#define DA_PROTOCOL 0
#endif

static bool (*attachment)(void);
void da_attachment_probe(bool (*probe)(void)) { attachment = probe; }

// Attached now, not merely prepared: that flag survives the detach.
bool da_debugger_present(void) { return attachment ? attachment() : hd_debugger_attached(); }

bool da_plausible_region(const void *address) {
    uintptr_t value = (uintptr_t)address;
    if (!value || value == (uintptr_t)-1) return false;
    // Leftovers of an unserviced breakpoint rather than an address.
    if (value == 0x690000e0ull || value == 0xcccccccc690000e0ull) return false;
    return (value & ((uintptr_t)getpagesize() - 1)) == 0;
}

#if DA_PROTOCOL
// x16 selects the command; naked, the protocol names registers.
__attribute__((noinline, optnone, naked))
static void *jit26_prepare_region(void *address __attribute__((unused)),
                                  size_t length __attribute__((unused))) {
    __asm__ volatile("mov x16, #1\n"
                     "brk #0xf00d\n"
                     "ret\n");
}
__attribute__((noinline, optnone, naked))
static void jit26_detach(void) {
    __asm__ volatile("mov x16, #0\n"
                     "brk #0xf00d\n"
                     "ret\n");
}
#endif

// Ask whatever is attached to let go.
static bool da_detached(FILE *log) {
    if (!da_debugger_present()) return true;
#if DA_PROTOCOL
    jit26_detach();
#else
    if (log) fprintf(log, "[debugger] nothing here can ask a debugger to let go\n");
#endif
    bool attached = da_debugger_present();
    if (log) fprintf(log, "[debugger] asked to let go; %s attached\n", attached ? "still" : "no longer");
    return !attached;
}

bool da_request_arena(NativeCodeMemory *memory, size_t size, FILE *log) {
#if !DA_PROTOCOL
    (void)memory; (void)size;
    if (log) fprintf(log, "[debugger] the breakpoint protocol exists only on an arm64 device\n");
    return false;
#else
    if (!da_debugger_present()) {
        if (log) fprintf(log, "[debugger] nothing has prepared this process; not trapping\n");
        return false;
    }
    void *executable = NULL;
    for (unsigned attempt = 0; attempt < 3 && !executable; attempt++) {
        if (attempt) usleep(50 * 1000);   // the script can be busy for a moment
        if (log) { fprintf(log, "[debugger] requesting %zu bytes, attempt %u\n", size, attempt + 1); fflush(log); }
        // Null selects the debugger's own allocation; ours stays unexecutable.
        void *candidate = jit26_prepare_region(NULL, size);
        if (da_plausible_region(candidate)) executable = candidate;
        else if (log) fprintf(log, "[debugger] attempt %u answered %p\n", attempt + 1, candidate);
    }
    if (!executable) {
        if (log) fprintf(log, "[debugger] no executable region was provided\n");
        return false;
    }
    // What comes back is execute-only; the writable view is ours.
    if (!da_adopt_region(memory, executable, size, log)) return false;
    if (log) fprintf(log, "[debugger] arena rx=%p rw=%p size=%zu protection=%#x\n",
                     memory->executable, memory->writable, memory->size,
                     hd_protection(memory->executable));
    return true;
#endif
}

bool da_adopt_region(NativeCodeMemory *memory, void *region, size_t size, FILE *log) {
    if (nc_adopt(memory, region, size)) return true;
    int refusal = errno;
    size_t page = (size_t)getpagesize();
    // Give back exactly what was asked for, or nothing.
    bool released = region && !((uintptr_t)region % page) && size && !(size % page) &&
                    size <= NC_MAX_ARENA && !munmap(region, size);
    if (log) fprintf(log, "[debugger] region %p of %zu bytes refused errno=%d, %s\n",
                     region, size, refusal, released ? "given back" : "not given back");
    return false;
}

bool da_release_debugger(const NativeCodeMemory *memory, FILE *log) {
    if (!memory || !memory->executable) return false;
    (void)da_detached(log);
    // Whether execute survives the detach is the device's answer.
    bool executable = hd_is_executable(memory->executable);
    if (log) fprintf(log, "[debugger] the arena %s executable (protection %#x)\n",
                     executable ? "is still" : "is no longer", hd_protection(memory->executable));
    return executable;
}

// Every route into guest code passes here.
bool da_entry_allowed(const NativeCodeMemory *memory, FILE *log) {
    if (!memory || !memory->executable) return false;
    if (!da_detached(log)) {
        if (log) fprintf(log, "[debugger] something is still attached to this process\n");
        return false;
    }
    if (!hd_is_executable(memory->executable)) {
        if (log) fprintf(log, "[debugger] the arena is not executable: nothing prepared it,"
                              " or it did not survive detaching\n");
        return false;
    }
    return true;
}

static sigjmp_buf da_probe_jump;
static volatile sig_atomic_t da_probe_fault;

static void da_probe_signal(int number) {
    da_probe_fault = number;
    siglongjmp(da_probe_jump, 1);
}

bool da_entry_probe(const NativeCodeMemory *memory, size_t offset, FILE *log) {
    if (!memory || !memory->executable || !memory->writable ||
        !memory->published || offset > memory->size || 8 > memory->size - offset) {
        if (log) fprintf(log, "[debugger] entry probe rejected: invalid arena or offset\n");
        return false;
    }
    if (!(hd_protection((char *)memory->executable + offset) & VM_PROT_EXECUTE)) {
        if (log) fprintf(log, "[debugger] entry probe refused: initializer page is not executable\n");
        return false;
    }

    uint32_t saved[2];
    memcpy(saved, (char *)memory->writable + offset, sizeof saved);
    const uint32_t sample[2] = {0x52800540, 0xd65f03c0}; // mov w0,#42; ret
    if (!nc_write(memory, offset, sample, sizeof sample)) {
        if (log) fprintf(log, "[debugger] entry probe rejected: could not stage sample errno=%d\n", errno);
        return false;
    }

    struct sigaction bus = {0}, segv = {0}, ill = {0};
    struct sigaction old_bus = {0}, old_segv = {0}, old_ill = {0};
    bus.sa_handler = da_probe_signal;
    segv.sa_handler = da_probe_signal;
    ill.sa_handler = da_probe_signal;
    sigemptyset(&bus.sa_mask);
    sigemptyset(&segv.sa_mask);
    sigemptyset(&ill.sa_mask);
    sigaction(SIGBUS, &bus, &old_bus);
    sigaction(SIGSEGV, &segv, &old_segv);
    sigaction(SIGILL, &ill, &old_ill);

    da_probe_fault = 0;
    int value = -1;
    if (sigsetjmp(da_probe_jump, 1) == 0) {
        int (*function)(void) = (int (*)(void))((char *)memory->executable + offset);
        sys_icache_invalidate(function, sizeof sample);
        value = function();
    }

    sigaction(SIGBUS, &old_bus, NULL);
    sigaction(SIGSEGV, &old_segv, NULL);
    sigaction(SIGILL, &old_ill, NULL);
    bool restored = nc_write(memory, offset, saved, sizeof saved);
    bool success = !da_probe_fault && value == 42 && restored;
    if (log) {
        if (da_probe_fault) {
            const char *name = da_probe_fault == SIGBUS ? "BUS" :
                               da_probe_fault == SIGSEGV ? "SEGV" : "ILL";
            fprintf(log, "[debugger] entry probe faulted with SIG%s at offset=%zu\n",
                    name, offset);
        }
        else
            fprintf(log, "[debugger] entry probe returned=%d expected=42 restored=%s\n",
                    value, restored ? "yes" : "no");
    }
    return success;
}
