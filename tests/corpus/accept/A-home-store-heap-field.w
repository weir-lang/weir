// corpus.md §5.K.55 A-home-store-heap-field ✅ R-Home: a homed struct's `Ptr[heap]` field is stored a heap pointer: only a home-relative field must hold its home's values (value 1)
// `s: B[a]`; `s.q = …` stores a `Ptr[heap] P`, which `q`'s declared type names, not `home` (R-Home). (kills `src/check/expr.rs:2652:38: replace || with && in Checker<'p>::home_store`)
//~ OUTCOME value 1
struct P: forget copy { x: Int }
struct B: destruct { q: Ptr[heap] P, b: Box[home] P }
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    with a {
        let s: B[a] = unsafe { B { q: alloc_raw<P>[al](1usize), b: new[a.alloc] P { x: 2 } } };
        let old = s.q;
        unsafe { s.q = alloc_raw<P>[al](1usize) };
        unsafe { free_raw[fr](old, 1usize); free_raw[fr](s.q, 1usize) };
        destroy s;
    };
    destroy a;
    1
}
