// corpus.md §5.K.6 R-region-param-result ❌ R-Escape

// `mk` owns `a` and releases it on return, so its result cannot name `a` (region-liveness monitor).
//~ ERROR R-Escape @6
//~ UNCHECKED violation region-liveness
fn mk(a: Arena) -> Ref[a] Int { alloc_ref(a, 7) }
fn main[al: Alloc]() -> Int {
    let r = mk(arena[al]());
    *r
}
//| fn mk(a: Arena) -> Ref[a] Int { alloc_ref(a, 7) }
