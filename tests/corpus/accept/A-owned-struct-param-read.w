// corpus.md §5.K.4 A-owned-struct-param-read ✅ R-Escape: R-owned-struct-param-released's neighbours: the `Ref` is read while the parameter still owns the home, and the struct is handed back under the region the signature names
//~ OUTCOME value 6
struct P: forget copy { x: Int }
struct WA: forget { r: Ref[home] P, a: Arena }
fn named<r: region>(w: WA[r]) -> Int { let z = w.r; let n = (*z).x; destroy w; n }
fn back<r: region>(w: WA[r]) -> WA[r] { let z = w.r; (*z).x = 3; w }
fn inside<r: region>(o: Option<WA[r]>) -> Option<WA[r]> { match &o { Some(w) => { (*w.r).x = (*w.r).x +% 1 }, None => () }; o }
fn main[al: Alloc]() -> Int {
    let a = arena[al](); let r = alloc_ref(a, P { x: 2 });
    let o = inside(Some<WA[a]>(back(WA { r: r, a: a })));
    match o { Some(w) => 2 +% named(w), None => 0 }
}
