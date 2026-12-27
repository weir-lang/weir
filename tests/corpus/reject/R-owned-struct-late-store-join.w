// corpus.md §5.K.4 R-owned-struct-late-store-join ❌ R-Escape: a borrow stored into the home of a struct already in an `Option`, on one path of a branch or of a loop, is used past the join once what it borrows is gone: read in place, through a borrow kept, by a closure, or through a `Ref` taken from the struct moved out again
//~ ERROR R-Escape @14
//~ ERROR R-Escape @15
//~ ERROR R-Escape @16
//~ ERROR R-Escape @17
//~ ERROR R-Escape @18
//~ ERROR R-Escape @19
//~ UNCHECKED violation borrow-liveness
// The store is the storing path's binder's; the other path binds the home later in the text (decision 16811).
struct P: forget copy { x: Int, q: &Int }
struct WA: forget { r: Ref[home] P, a: Arena }
fn id<T>(x: T) -> T { x }
fn rq<r: region>(x: Ref[r] P) -> Int { *(*x).q }
fn first[al: Alloc]() -> Int { let z = 7; let a = arena[al](); let r = alloc_ref(a, P { x: 2, q: &z }); let w = WA { r: r, a: a }; let s = { let y = 3; let b = if (*w.r).x == 2 { let v = id<WA[a]>(w); let o = Some<WA[a]>(v); match &o { Some(w) => { (*w.r).q = &y }, None => () }; o } else { let u = id<WA[a]>(w); Some<WA[a]>(u) }; b }; match &s { Some(w) => *(*w.r).q, None => 0 } }
fn second[al: Alloc]() -> Int { let z = 7; let a = arena[al](); let r = alloc_ref(a, P { x: 2, q: &z }); let w = WA { r: r, a: a }; let s = { let y = 3; let b = if (*w.r).x == 9 { let u = id<WA[a]>(w); Some<WA[a]>(u) } else { let v = id<WA[a]>(w); let o = Some<WA[a]>(v); match &o { Some(w) => { (*w.r).q = &y }, None => () }; o }; b }; match &s { Some(w) => *(*w.r).q, None => 0 } }
fn breaks[al: Alloc]() -> Int { let z = 7; let a = arena[al](); let r = alloc_ref(a, P { x: 2, q: &z }); let w = WA { r: r, a: a }; let s = { let y = 3; let b = loop { if (*w.r).x == 2 { break { let v = id<WA[a]>(w); let o = Some<WA[a]>(v); match &o { Some(w) => { (*w.r).q = &y }, None => () }; o } } else { break { let u = id<WA[a]>(w); Some<WA[a]>(u) } } }; b }; match &s { Some(w) => *(*w.r).q, None => 0 } }
fn read[al: Alloc]() -> Int { let z = 7; let a = arena[al](); let r = alloc_ref(a, P { x: 2, q: &z }); let w = WA { r: r, a: a }; let y = new[al] (3); let s = if (*w.r).x == 2 { let v = id<WA[a]>(w); let o = Some<WA[a]>(v); match &o { Some(w) => { (*w.r).q = &*y }, None => () }; o } else { let u = id<WA[a]>(w); Some<WA[a]>(u) }; let k = match &s { Some(w) => (*w.r).q, None => loop {} }; destroy[al] y; *k }
fn called[al: Alloc]() -> Int { let z = 7; let a = arena[al](); let r = alloc_ref(a, P { x: 2, q: &z }); let w = WA { r: r, a: a }; let y = new[al] (3); let s = if (*w.r).x == 2 { let v = id<WA[a]>(w); let o = Some<WA[a]>(v); match &o { Some(w) => { (*w.r).q = &*y }, None => () }; o } else { let u = id<WA[a]>(w); Some<WA[a]>(u) }; let f = || -> Int { match &s { Some(w) => *(*w.r).q, None => 0 } }; destroy[al] y; f() }
fn taken[al: Alloc]() -> Int { let z = 7; let a = arena[al](); let r = alloc_ref(a, P { x: 2, q: &z }); let w = WA { r: r, a: a }; let y = new[al] (3); let s = { let v = id<WA[a]>(w); let o = Some<WA[a]>(v); match &o { Some(w) => { (*w.r).q = &*y }, None => () }; o }; match s { Some(t) => { let h = t.r; destroy[al] y; rq(h) }, None => loop {} } }
fn main[al: Alloc]() -> Int { first[al]() +% second[al]() +% breaks[al]() +% read[al]() +% called[al]() +% taken[al]() }
