// Decision 249: a binding of an uninhabited type (`!`, a struct holding one, a borrow of one, an
// empty enum) is unreachable, so using it at another type, or projecting, matching or dereferencing
// it, lowers.
// Replaces tests/native.rs `never_binding_dead_code_differential`.
struct S: forget { x: !, y: Int }
enum V: forget {}
enum E: forget { A(S), B(Int), C(V) }
fn get(e: E) -> Int {
    match e { A(s) => { let t: Str = s.x; s.y }, B(n) => n, C(v) => { let k: Str = match v {}; 0 } }
}
fn main() -> Int { get(B(3)) }

//> outcome: value 3
//> trace:
