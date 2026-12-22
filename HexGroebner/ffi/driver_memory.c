/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Process memory policy for the standalone F4 driver executables only.

   The Lean runtime's allocator (mimalloc) reserves its arena with
   MADV_HUGEPAGE, so under the `transparent_hugepage/enabled=madvise` kernel
   setting the arena is huge-page eligible. What a huge-page fault costs
   depends on `transparent_hugepage/defrag`. Under `defer` it never compacts
   synchronously: it takes a huge page if one is free and otherwise falls back
   to 4 KiB pages, leaving compaction to kcompactd. Under `madvise` (the
   kernel default) a fault in an MADV_HUGEPAGE region compacts memory
   synchronously when no huge page is free, so on a busy host with fragmented
   memory it is charged as system time to the faulting thread; noon9 under
   24 concurrent jobs spent 0.3-0.7 s of system time per run this way, against
   about 0.1 s alone. Huge pages save 4 KiB faults and TLB misses, about a
   sixth of noon9's user time alone; under load that compaction can outweigh
   the saving. The drivers keep the inherited policy under either setting.
   `HEX_GROEBNER_THP=0` disables huge pages for the whole process, for
   comparisons.

   mimalloc also purges (decommits) free arena pages one second after they
   become free. F4 frees and reallocates its matrices, rows and caches every
   round, so purged pages are faulted in again almost at once; that refault
   traffic is most of the drivers' system time. The drivers therefore disable
   purging, unless `MIMALLOC_PURGE_DELAY` is set. Pages freed by one round
   are reused by the next; peak RSS can rise by the free pages the process
   holds at its peak.

   mimalloc reserves address space for its arenas in chunks of at least 1 GiB,
   growing as more arenas are needed, so the reserved address space of a large
   run exceeds its committed memory by up to a whole chunk. The corpus protocol
   caps address space at 8 GiB (RLIMIT_AS), and kat15-15 reached that cap at
   about 7.2 GiB of resident memory. The drivers reserve 256 MiB arenas
   instead, unless `MIMALLOC_ARENA_RESERVE` is set; that brings its peak
   address space to 7.78 GiB. Arenas stay large enough that
   allocation is unaffected.

   The constructor runs before `main` and Lean module initialization, after
   mimalloc's own initialization has read its environment options, so it sets
   the option directly. Library code never changes process state; only the
   driver executables link this object. Other platforms are unaffected. */
#if defined(__linux__)
#include <lean/mimalloc.h>
#include <stdlib.h>
#include <sys/prctl.h>

__attribute__((constructor)) static void hex_groebner_driver_memory(void) {
    const char *mode = getenv("HEX_GROEBNER_THP");
    if (mode && mode[0] == '0' && mode[1] == 0) (void)prctl(PR_SET_THP_DISABLE, 1L, 0L, 0L, 0L);
    if (!getenv("MIMALLOC_PURGE_DELAY")) mi_option_set(mi_option_purge_delay, -1);
    if (!getenv("MIMALLOC_ARENA_RESERVE")) mi_option_set(mi_option_arena_reserve, 256L * 1024);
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
