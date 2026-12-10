// corpus.md §5.W.4 A-glue-home-user-heap-free ✅ R-DropRow clause 9: a user glue's `f: Free[home]` for `H[a]` skips `destroy[fr]`'s heap `Free` and takes the arena owner's `free`
// Was R-Home while `caps` went positionally to `H`'s own `drop` (decision 552); the capability serving another region is not one `f` can take (decision 2160).
//~ OUTCOME value 0
struct P: forget { n: Int }
struct H: destruct { p: Ptr[home] P } drop[f: Free[home]] { unsafe { free_raw[f](self.p, 1usize) } }
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    with a {
        let h: H[a] = unsafe { H { p: alloc_raw<P>[a.alloc](1usize) } };
        destroy[fr] h;
    };
    0
}
