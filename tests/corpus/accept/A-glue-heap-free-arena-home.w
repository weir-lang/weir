// corpus.md §5.K.40 A-glue-heap-free-arena-home ✅ R-Home: the glue of an arena-homed `H[a]` declares `f: Free[heap]`, which `fr` serves: only `home` maps to the value's region
// Trace `drop:h`, value 0 (decision 552). (kills `src/check/drops.rs:39:24: replace match guard r == HOME with true in Glue<'_>::region`: `heap` would be `a`, which `fr` does not serve, R-Home)
//~ OUTCOME value 0
//~ TRACE drop:h
struct P: forget { n: Int }
struct H: destruct { p: Ptr[home] P } drop[f: Free[heap]] { event("drop:h") }
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    with a {
        let h: H[a] = unsafe { H { p: alloc_raw<P>[a.alloc](1usize) } };
        destroy[fr] h;
    };
    0
}
