// corpus.md §5.P.3 R-alloc-clause-sched ❌ R-AllocNoSuspend

// `fallible alloc(n: Int) { with e = LocalExecutor { e.readable() }; up.alloc(n) }` suspends only on an executor the clause installs: no S edge escapes, but the clause reaches a scheduling point, so every allocation site would be one (decision 139). `SAlloc`'s clause suspends only on an executor it installs itself: no S edge escapes, but the clause reaches a scheduling point, which R-AllocNoSuspend excludes so that every `Alloc` bound is `quiet` and `any` (decision 139).
//~ ERROR R-AllocNoSuspend @5
handler SAlloc[up: Alloc] for Alloc region up { fallible alloc(l: Layout) { with e = LocalExecutor { e.readable() }; up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[al: Alloc]() -> Int { with a = SAlloc[al] { alloc_raw<Int>[a](1usize); 1 } }
