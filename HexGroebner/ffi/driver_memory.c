/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Process memory policy for the standalone F4 driver executables only.

   The Lean runtime's allocator reserves its arena with MADV_HUGEPAGE, so
   under the `transparent_hugepage/enabled=madvise` kernel setting nearly all
   of the driver's memory is huge-page eligible. A 2 MiB fault zeroes the
   whole page and, under `defrag=madvise`, may compact memory synchronously.
   For runs of a few milliseconds that fixed cost is a large share of the
   process time. For long runs, huge pages save the 4 KiB faults and TLB
   misses on the multi-GiB working set.

   The driver therefore starts with transparent huge pages disabled and lets
   a detached thread clear the flag after `HUGE_PAGE_DELAY_NS` of wall time.
   The kernel consults the flag at each page fault, so a process that is
   still running then takes huge pages for every later fault in the arena.
   Pages touched before then stay 4 KiB pages.

   The constructor runs before `main` and Lean module initialization.
   `HEX_GROEBNER_THP=1` keeps the inherited policy from the start, and
   `HEX_GROEBNER_THP=0` keeps huge pages disabled throughout, for comparisons.
   Library code never changes process state; only the driver executables link
   this object. Other platforms are unaffected. */
#if defined(__linux__)
#include <pthread.h>
#include <stdlib.h>
#include <sys/prctl.h>
#include <time.h>

#define HUGE_PAGE_DELAY_NS 50000000L

static void *hex_groebner_enable_huge_pages(void *unused) {
    (void)unused;
    struct timespec delay = {0, HUGE_PAGE_DELAY_NS};
    while (nanosleep(&delay, &delay) != 0) {
    }
    (void)prctl(PR_SET_THP_DISABLE, 0L, 0L, 0L, 0L);
    return NULL;
}

__attribute__((constructor)) static void hex_groebner_driver_memory(void) {
    const char *mode = getenv("HEX_GROEBNER_THP");
    int keep = mode && mode[0] == '1' && mode[1] == 0;
    int never = mode && mode[0] == '0' && mode[1] == 0;
    if (keep) return;
    if (prctl(PR_SET_THP_DISABLE, 1L, 0L, 0L, 0L) != 0 || never) return;
    pthread_attr_t attr;
    pthread_t thread;
    if (pthread_attr_init(&attr) != 0) return;
    (void)pthread_attr_setdetachstate(&attr, PTHREAD_CREATE_DETACHED);
    (void)pthread_attr_setstacksize(&attr, 65536);
    (void)pthread_create(&thread, &attr, hex_groebner_enable_huge_pages, NULL);
    (void)pthread_attr_destroy(&attr);
}
#endif

/* The Lean runtime reserves a 1 GiB stack for each thread it starts: the
   thread that runs `main` and the event-loop thread. The 2 GiB of reserved
   address space counts against RLIMIT_AS although almost none of it is ever
   touched, and the corpus protocol caps address space at 8 GiB. The driver
   asks for 64 MiB stacks instead, unless `LEAN_STACK_SIZE_KB` is already set.
   The runtime reads the variable when it starts those threads, after this
   constructor. */
#include <stdlib.h>

__attribute__((constructor)) static void hex_groebner_driver_stacks(void) {
    (void)setenv("LEAN_STACK_SIZE_KB", "65536", 0);
}

typedef int hex_groebner_driver_memory_unit;
