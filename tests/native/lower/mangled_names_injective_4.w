// Decision 250: instance, layout and frame names are injective, so `One<Int>` and a struct spelled
// like its mangled name keep distinct layouts.
// Replaces tests/native.rs `mangled_names_injective_differential`.
struct One<A: copy>: forget copy { a: A }
struct One__M_Int: forget copy { a: Int, b: Int, c: Int }
fn main() -> Int {
    let p = One<Int> { a: 1 };
    let q = One__M_Int { a: 10, b: 20, c: 30 };
    p.a +% q.c
}

//> outcome: value 31
//> trace:
