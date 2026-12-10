// corpus.md §5.M.2 R-project-moved-field ❌ W-Move

// `a.b` moves a field out (W-Move); projecting `b` from the temporary `{ a }` then reads the moved-out field (object-liveness monitor).
//~ ERROR W-Move @11
//~ ERROR W-Move @12
//~ UNCHECKED violation object-liveness
struct B: forget { n: Int }
struct A: forget { b: B, c: B }
fn main() -> Int {
    let a = A { b: B { n: 1 }, c: B { n: 2 } };
    let x = a.b;
    let y = { a }.b;
    y.n
}
