// corpus.md §5.K.4 R-owned-struct-emptied-alias ❌ R-Escape: a `Ref` taken out of the struct in a parameter's `Option`, used after the parameter is emptied by an assignment, by a callee or by a move
//~ ERROR R-Escape @11
//~ ERROR R-Escape @12
//~ ERROR R-Escape @13
//~ UNCHECKED violation region-liveness
struct P: forget copy { x: Int }
struct WA: forget { r: Ref[home] P, a: Arena }
fn clear<r: region>(o: &mut Option<WA[r]>) -> Unit { let g = replace(o, None<WA[r]>); () }
fn id<T>(x: T) -> T { x }
fn node<r: region>(w: &WA[r]) -> Ref[r] P { (*w).r }
fn write<r: region>(o: Option<WA[r]>) -> Int { let z = match &o { Some(w) => node(w), None => loop {} }; o = None<WA[r]>; (*z).x }
fn call<r: region>(o: Option<WA[r]>) -> Int { let z = match &o { Some(w) => node(w), None => loop {} }; clear(&mut o); (*z).x }
fn moved<r: region>(o: Option<WA[r]>) -> Int { let z = match &o { Some(w) => node(w), None => loop {} }; let u = id<Option<WA[r]>>(o); destroy u; (*z).x }
fn mk[al: Alloc](k: Int) -> Int { let a = arena[al](); let r = alloc_ref(a, P { x: k }); let o = Some<WA[a]>(WA { r: r, a: a }); if k == 0 { write(o) } else { if k == 1 { call(o) } else { moved(o) } } }
fn main[al: Alloc]() -> Int { mk[al](0) +% mk[al](1) +% mk[al](2) }
