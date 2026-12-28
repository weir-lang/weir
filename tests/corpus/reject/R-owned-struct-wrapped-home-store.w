// corpus.md §5.K.4 R-owned-struct-wrapped-home-store ❌ R-Store: a borrow of a local stored into the home of a struct inside a parameter's `Option`, `Arc` or destructible wrapper, read once the local is gone: by the caller, through its clone, or by the destructor
//~ ERROR R-Store @11
//~ ERROR R-Store @12
//~ ERROR R-Store @13
//~ UNCHECKED violation borrow-liveness
// The parameter's home takes no store (R-Store clause 3): no exit of the function would judge it.
struct P: forget copy { x: Int, q: &Int }
struct WA: forget { r: Ref[home] P, a: Arena }
struct D: destruct { x: Int, q: &Int } drop { let k = *self.q; () }
struct WT: destruct { r: Ref[home] D, s: Ref[home] D, a: Tracked[D] }
fn opt<r: region>(o: Option<WA[r]>) -> Option<WA[r]> { let y = 3; match &o { Some(w) => { (*w.r).q = &y }, None => () }; o }
fn clone<r: region>[f: Free](g: Arc[_] WA[r]) -> Unit { let y = 3; (*(*g).r).q = &y; destroy[f] g }
fn glue<r: region>[f: Free](o: Option<WT[r]>) -> Unit { match &o { Some(w) => { (*w.r).q = &(*w.s).x }, None => () }; destroy[f] o }
fn shared[al: Alloc]() -> Int { let z = 7; let a = arena[al](); let r = alloc_ref(a, P { x: 2, q: &z }); let w = WA { r: r, a: a }; let g = arc[al](w); let c = arc_clone(&g); clone[al](c); let n = *(*(*g).r).q; destroy[al] g; n }
fn main[al: Alloc]() -> Int { let z = 7; let a = arena[al](); let r = alloc_ref(a, P { x: 2, q: &z }); let w = WA { r: r, a: a }; let n = match opt(Some<WA[a]>(w)) { Some(v) => *(*v.r).q, None => 0 }; n +% shared[al]() }
