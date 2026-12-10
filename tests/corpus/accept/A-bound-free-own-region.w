// corpus.md §5.P.1 A-bound-free-own-region ✅ One check of `fn d[f: Free](b: Box[_] P) -> Int { let n = b.x; destroy b; n }` serves three calls, each supplying the `Free` of the region its box is in

// `d[a.free](x) + d[c.free](y) + d[f](new[al] P { x: 3 })`, with `x` in arena `a`, `y` in arena `c` and the last box in the root heap. Value 6.
//~ OUTCOME value 6
struct P: forget { x: Int }
fn d[f: Free](b: Box[_] P) -> Int { let n = b.x; destroy b; n }
fn main[al: Alloc, f: Free]() -> Int {
    let a = arena[al]();
    let c = arena[al]();
    let x = with a { new[a.alloc] P { x: 1 } };
    let y = with c { new[c.alloc] P { x: 2 } };
    d[a.free](x) +% d[c.free](y) +% d[f](new[al] P { x: 3 })
}
