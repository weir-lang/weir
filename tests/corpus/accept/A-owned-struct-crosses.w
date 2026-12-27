// corpus.md §5.K.4 A-owned-struct-crosses ✅ R-Escape: a struct owning its home goes through a generic call, a call naming its region, `arc`, a `Mutex` and a chain of them, and its nodes are read where it lands
// Each crossing kept the struct dependent on the local it left, by the region its own arena owns (clause 15, decision 16800).
//~ OUTCOME value 29
struct P: forget copy { x: Int, q: &Int }
struct WA: forget { r: Ref[home] P, a: Arena }
fn id<T>(x: T) -> T { x }
fn thru<r: region>(x: WA[r]) -> WA[r] { x }
fn rd<r: region>(b: &Arc[_] WA[r]) -> Int { *(*(**b).r).q }
fn calls[al: Alloc]() -> Int { let z = 7; let a = arena[al](); let r = alloc_ref(a, P { x: 2, q: &z }); let w = WA { r: r, a: a };  let v = id<WA[a]>(w); let u = thru(v); (*u.r).x }
fn shared[al: Alloc]() -> Int { let z = 7; let a = arena[al](); let r = alloc_ref(a, P { x: 2, q: &z }); let w = WA { r: r, a: a };  let v = arc[al](id<WA[a]>(w)); let c = arc_clone(&v); destroy[al] v; let n = rd(&c); destroy[al] c; n }
fn wrapped[al: Alloc]() -> Int { let z = 7; let a = arena[al](); let r = alloc_ref(a, P { x: 2, q: &z }); let w = WA { r: r, a: a };  let o = id<Option<WA[a]>>(Some<WA[a]>(w)); match o { Some(q) => { let v = thru(q); *(*v.r).q }, None => 0 } }
fn boxed[al: Alloc]() -> Int { let z = 7; let a = arena[al](); let r = alloc_ref(a, P { x: 2, q: &z }); let w = WA { r: r, a: a };  let v = new[al] (thru(w)); let n = (*(*v).r).x; let u = unbox[al](v); n +% (*u.r).x +% *(*u.r).q }
fn locked[al: Alloc, l: Lock]() -> Int { let z = 7; let a = arena[al](); let r = alloc_ref(a, P { x: 2, q: &z }); let w = WA { r: r, a: a };  let m = mutex(id<WA[a]>(w)); l.with_lock(&m, for<r: region> |c: &mut WA[r]| -> Int { (*(*c).r).x }) }
fn main[al: Alloc, l: Lock]() -> Int { calls[al]() +% shared[al]() +% wrapped[al]() +% boxed[al]() +% locked[al, l]() }
