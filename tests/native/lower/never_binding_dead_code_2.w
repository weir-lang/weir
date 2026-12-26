// Decision 249: a binding of an uninhabited type (`!`, a struct holding one, a borrow of one, an
// empty enum) is unreachable, so using it at another type, or projecting, matching or dereferencing
// it, lowers.
// Replaces tests/native.rs `never_binding_dead_code_differential`.
enum E: forget { A(!), B(Int) }
fn f(e: E) -> Int { match e { A(x) => x.foo, B(n) => n } }
fn g(e: E) -> Int { match e { A(x) => match x { Some(y) => y, None => 0 }, B(n) => n } }
fn h(e: E) -> Int { match e { A(x) => *x, B(n) => n } }
fn main() -> Int { f(B(4)) +% g(B(5)) +% h(B(6)) }

//> outcome: value 15
//> trace:
