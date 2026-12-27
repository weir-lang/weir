// corpus.md §5.K.4 R-owned-struct-crossed-alias ❌ R-Escape: a `Ref`, a borrow of a node and a borrow stored in a node, each kept from before a struct owning its home crossed, used once the struct or what the node borrows is gone
//~ ERROR R-Escape @11
//~ ERROR R-Escape @12
//~ ERROR R-Escape @13
//~ UNCHECKED violation object-liveness
// The struct takes its region along (clause 15); what names the region beside it still depends on the region's binder.
struct P: forget copy { x: Int, q: &Int }
struct WA: forget { r: Ref[home] P, a: Arena }
fn id<T>(x: T) -> T { x }
fn rq<r: region>(x: &Box[heap] WA[r]) -> Int { *(*(**x).r).q }
fn reference[al: Alloc]() -> Int { let z = 7; let a = arena[al](); let r = alloc_ref(a, P { x: 2, q: &z }); let w = WA { r: r, a: a }; let v = id<WA[a]>(w); destroy v; (*r).x }
fn borrowed[al: Alloc]() -> Int { let z = 7; let a = arena[al](); let r = alloc_ref(a, P { x: 2, q: &z }); let w = WA { r: r, a: a }; let b = &(*r).x; let v = arc[al](w); destroy[al] v; *b }
fn stored[al: Alloc[heap]]() -> Int { let z = 7; let a = arena[al](); let r = alloc_ref(a, P { x: 2, q: &z }); let w = WA { r: r, a: a }; let v = new[al] (w); let y = new[al] (9); (*(*v).r).q = &*y; let u = id<Box[heap] WA[a]>(v); destroy[al] y; let n = rq(&u); destroy[al] u; n }
fn main[al: Alloc]() -> Int { stored[al]() +% borrowed[al]() +% reference[al]() }
