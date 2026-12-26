// Decision 250: instance, layout and frame names are injective, so `One<Int>` and a struct spelled
// like its mangled name keep distinct layouts.
// Replaces tests/native.rs `mangled_names_injective_differential`.
struct One<A: copy>: forget copy { a: A }
struct One_Int: forget copy { a: Int, b: Int, c: Int }
enum Opt<T: copy>: forget copy { S(T), N }
fn first(o: Opt<One<Int>>) -> Int { match o { S(x) => x.a, N => 0 } }
fn second(o: Opt<One_Int>) -> Int { match o { S(x) => x.a +% x.b +% x.c, N => 0 } }
fn main() -> Int {
    let p = S<One<Int>>(One<Int> { a: 1 });
    let q = S<One_Int>(One_Int { a: 10, b: 20, c: 30 });
    first(p) +% second(q)
}

//> outcome: value 61
//> trace:
