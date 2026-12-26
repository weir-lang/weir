// Decision 250: instance, layout and frame names are injective, so `One<Int>` and a struct spelled
// like its mangled name keep distinct layouts.
// Replaces tests/native.rs `mangled_names_injective_differential`.
struct One<A: copy>: forget copy { a: A }
struct One_Int: forget copy { a: Int, b: Int, c: Int }
struct Pair<X: copy, Y: copy>: forget copy { x: X, y: Y }
fn main() -> Int {
    let p = Pair<One<Int>, Int> { x: One<Int> { a: 1 }, y: 2 };
    let q = Pair<One_Int, Int> { x: One_Int { a: 10, b: 20, c: 30 }, y: 40 };
    let r = q.x;
    r.c +% q.y +% p.x.a +% p.y
}

//> outcome: value 73
//> trace:
