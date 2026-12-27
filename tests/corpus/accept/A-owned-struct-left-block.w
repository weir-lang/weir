// corpus.md §5.K.4 A-owned-struct-left-block ✅ R-Escape: R-owned-struct-left-block's neighbour: a block's and an arm's value carry the struct and its home out, with a borrow stored that outlives both
//~ OUTCOME value 21
struct P: forget copy { x: Int, q: &Int }
struct WA: forget { r: Ref[home] P, a: Arena }
fn main[al: Alloc]() -> Int {
    let z = 7; let a = arena[al]();
    let o = { let r = alloc_ref(a, P { x: 2, q: &z }); let w = WA { r: r, a: a }; let u = w; Some<WA[a]>(u) };
    let v = match o { Some(q) => q, None => loop {} };
    let y = 9; (*v.r).q = &y; let n = *(*v.r).q;
    let e = { let t = v; t }; (*e.r).x = 3;
    n +% *(*e.r).q +% (*e.r).x
}
