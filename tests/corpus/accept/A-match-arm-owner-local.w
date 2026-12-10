// corpus.md §5.T A-match-arm-owner-local ✅ A `match` arm allocates in the arena its pattern binds and reads the `Ref[a]` inside the arm; the arm's value names no region (decision 257)
//~ OUTCOME value 4

struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let o = Some<Arena>(arena[al]());
    match o { Some(a) => { let r = alloc_ref(a, P { x: 4 }); r.x }, None => 0 }
}
