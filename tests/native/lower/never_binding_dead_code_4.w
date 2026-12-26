// Decision 249: a binding of an uninhabited type (`!`, a struct holding one, a borrow of one, an
// empty enum) is unreachable, so using it at another type, or projecting, matching or dereferencing
// it, lowers.
// Replaces tests/native.rs `never_binding_dead_code_differential`.
enum E: forget { A(!), B(Int) }
fn f(e: &E) -> Int { match &*e { A(x) => *x, B(n) => *n } }
fn g(e: &E) -> Str { match &*e { A(x) => { let s: Str = *x; s }, B(n) => "b" } }
fn main() -> Int { let e = B(9); let s = g(&e); f(&e) }

//> outcome: value 9
//> trace:
