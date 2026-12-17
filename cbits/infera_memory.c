#include "Rts.h"
#include <unistd.h>
#include <stdio.h>

/* Bound the Haskell heap by the machine rather than by a constant: unless
   GHCRTS=-M chose a limit, allow three quarters of physical memory. Running
   past it raises HeapOverflow, which the CLI, REPL and run mode report as
   an out-of-memory fault instead of letting the system kill the process. */
/* infera --memory SIZE: an explicit limit in bytes. */
void infera_set_heap_limit(unsigned long long bytes) {
    unsigned long long blocks = bytes / BLOCK_SIZE;
    if (blocks == 0) blocks = 1;
    RtsFlags.GcFlags.maxHeapSize = blocks > 0xffffffffULL ? 0xffffffffU : (uint32_t)blocks;
}

void infera_cap_heap(void) {
    if (RtsFlags.GcFlags.maxHeapSize != 0) return;
    long pages = sysconf(_SC_PHYS_PAGES), size = sysconf(_SC_PAGESIZE);
    if (pages <= 0 || size <= 0) return;
    unsigned long long bytes = (unsigned long long)pages * (unsigned long long)size / 4 * 3;
    unsigned long long blocks = bytes / BLOCK_SIZE;
    RtsFlags.GcFlags.maxHeapSize = blocks > 0xffffffffULL ? 0xffffffffU : (uint32_t)blocks;
}

/* The RTS calls this when the heap limit is reached where no exception can
   be raised. It replaces the RTS message, which suggests +RTS -M (the infera
   command does not read +RTS), and exits with 2: no result. */
void OutOfHeapHook(W_ request_size, W_ heap_size) {
    (void)request_size;
    fprintf(stderr, "Error: out of memory: the heap limit of %llu MiB was reached "
                    "(three quarters of physical memory, or --memory)\n",
            (unsigned long long)heap_size / (1024 * 1024));
    fflush(stderr);
    _exit(2);
}
