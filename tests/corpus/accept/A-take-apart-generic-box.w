// corpus.md §5.T A-take-apart-generic-box ✅ W-Match clause 3: taking apart an instance of a generic struct binds each field at its type with the struct's type arguments substituted, as a variant's payloads are
// `Two<Box[heap] P, Int>`: `a` is the box, `b` the `Int`. 40 + 2.
//~ OUTCOME value 42
struct P: forget { x: Int }
struct Two<A, B>: destruct { a: A, b: B }
fn main[al: Alloc, f: Free]() -> Int {
    let t = Two<Box[heap] P, Int> { a: new[al] P { x: 40 }, b: 2 };
    match t { Two(a, b) => { let x = (*a).x; destroy[f] a; x +% b } }
}
//| let (a, b) = t;
