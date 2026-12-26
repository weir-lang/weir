// Decision 249: a binding of an uninhabited type (`!`, a struct holding one, a borrow of one, an
// empty enum) is unreachable, so using it at another type, or projecting, matching or dereferencing
// it, lowers.
// Replaces tests/native.rs `never_binding_dead_code_differential`.
enum E: forget { A(!), B(Int) }
struct P: forget { a: Int, b: Str }
fn f(e: E) -> Int {
    match e {
        A(x) => { let s: Str = x; let p: P = x; let n: Int = x +% 1; let q = x; n },
        B(n) => n,
    }
}
fn main() -> Int { f(B(4)) }

//> outcome: value 4
//> trace:
