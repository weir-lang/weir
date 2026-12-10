// corpus.md §5.K.43 A-type-walk-homed-droprow ✅ value 0: R-type-walk-homed-droprow with `Alloc[r]` supplied: `Two<A[heap], A[r]>` taken apart, `B`'s glue runs in each home, and both are served
// Decision 7289. `k`'s `Alloc[heap]` serves `B[heap]`'s glue and the heap boxes, `Alloc[r]` (which includes `Free[r]`) `B[r]`'s glue and the arena's boxes. One `destroy t` is outside the native slice, whose glue takes one capability of an effect (decision 7297), so `k` destroys each half, naming the heap's for `x`.
//~ OUTCOME value 0
struct B: destruct { c: Box[home] Int } drop[al: Alloc[home]] { () }
struct A: destruct { b: Box[home] B[home] }
struct Two<T, U>: destruct { x: T, y: U }
fn k<r: region>[al: Alloc[heap], ar: Alloc[r]](t: Two<A[heap], A[r]>) -> Int {
    match t { Two(x, y) => { destroy[al] x; destroy y; 0 } }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a {
        let y: A[a] = A { b: new[a.alloc] B { c: new[a.alloc] (2) } };
        let x: A[heap] = A { b: new[al] B { c: new[al] (1) } };
        k[al, a.alloc](Two<A[heap], A[a]> { x: x, y: y })
    }
}
