// Decision 249: a binding of an uninhabited type (`!`, a struct holding one, a borrow of one, an
// empty enum) is unreachable, so using it at another type, or projecting, matching or dereferencing
// it, lowers.
// Replaces tests/native.rs `never_binding_dead_code_differential`.
enum E: forget { A(!), B(Int) }
struct P: forget { a: Int, b: Str }
effect K { tail op f(x: !) -> Int; tail op g() -> Int; }
handler H for K { tail f(x: !) { match x { Some(y) => y, None => 0 } } tail g() { 7 } }
fn main() -> Int {
    let c = |x: !| -> Int { x.foo };
    let d = |e: E| -> Int { match e { A(x) => { let p: P = x; p.a }, B(n) => n } };
    with k = H { k.g() +% d(B(3)) }
}

//> outcome: value 10
//> trace:
