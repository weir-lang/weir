// Decision 250: instance, layout and frame names are injective, so `One<Int>` and a struct spelled
// like its mangled name keep distinct layouts.
// Replaces tests/native.rs `mangled_names_injective_differential`.
struct One<A: copy>: forget copy { a: A, b: Int }
struct One_Int: forget copy { b: Int, a: Int }
struct Pair<X: copy>: forget copy { x: X }
fn main() -> Int {
    let p = Pair<One<Int>> { x: One<Int> { a: 1, b: 2 } };
    let q = Pair<One_Int> { x: One_Int { b: 10, a: 20 } };
    let u = p.x;
    let v = q.x;
    u.a *% 1000 +% v.a
}

//> outcome: value 1020
//> trace:
