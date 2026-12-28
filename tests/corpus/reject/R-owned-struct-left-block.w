// corpus.md §5.K.4 R-owned-struct-left-block ❌ R-Escape: a borrow stored into the home of a struct whose binder ended with an earlier block, read once what it borrows is gone
//~ ERROR R-Escape @7
//~ ERROR R-Escape @8
//~ UNCHECKED violation borrow-liveness
struct P: forget copy { x: Int, q: &Int }
struct WA: forget { r: Ref[home] P, a: Arena }
fn inner[al: Alloc]() -> Int { let z = 7; let a = arena[al](); let r = alloc_ref(a, P { x: 2, q: &z }); let w = WA { r: r, a: a }; let v = { let u = w; Some<WA[a]>(u) }; { let y = 3; match &v { Some(w) => { (*w.r).q = &y }, None => () } }; match v { Some(v) => *(*v.r).q, None => 0 } }
fn main[al: Alloc]() -> Int { let z = 7; let a = arena[al](); let r = alloc_ref(a, P { x: 2, q: &z }); let w = WA { r: r, a: a }; let v = { let u = w; u }; { let y = 3; (*v.r).q = &y }; *(*v.r).q +% inner[al]() }
