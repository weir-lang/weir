// corpus.md §5.K.4 A-owned-struct-late-store-join ✅ R-Escape: R-owned-struct-late-store-join's neighbour: what the storing path's store borrows outlives every use past the join
//~ OUTCOME value 12
struct P: forget copy { x: Int, q: &Int }
struct WA: forget { r: Ref[home] P, a: Arena }
fn id<T>(x: T) -> T { x }
fn main[al: Alloc]() -> Int { let z = 7; let a = arena[al](); let r = alloc_ref(a, P { x: 2, q: &z }); let w = WA { r: r, a: a }; let y = 3; let s = if (*w.r).x == 2 { let v = id<WA[a]>(w); let o = Some<WA[a]>(v); match &o { Some(w) => { (*w.r).q = &y }, None => () }; o } else { let u = id<WA[a]>(w); Some<WA[a]>(u) }; let k = match &s { Some(w) => (*w.r).q, None => loop {} }; let m = *k; let n = match s { Some(t) => *(*t.r).q, None => 0 }; n +% m +% 6 }
