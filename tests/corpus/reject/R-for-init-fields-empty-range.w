// corpus.md §5.K.149 R-for-init-fields-empty-range ❌ R-Init: a counted `for` sets every field of `s`, but runs no iteration for `n = 0`, so its fields are read uninitialised after it
// R-for-init-empty-range field by field: the head's join reports nothing for a struct with no field to destroy whose body completes it, and the loop ended on its back edge's initialisation (decision 8720).
//~ ERROR R-Init @11
//~ UNCHECKED ill-formed
struct P: destruct { a: Int, b: Int }
fn f(n: Int) -> Int {
    let s: P = uninit;
    for k in 0..n {
        s.a = k; s.b = 1;
    };
    s.a +% s.b
}
fn main() -> Int { f(0) }
