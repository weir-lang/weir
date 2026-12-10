// corpus.md §5.K.149 R-for-init-out-empty-range ❌ R-Init: a counted `for` initialises `*p` for `p: &out Int`, but runs no iteration for `n = 0`, so `init` returns with `*p` unset and the caller reads `x` uninitialised
// R-for-init-empty-range through an `&out` referent: the return judged the back edge's initialisation (decision 8720).
//~ ERROR R-Init @9
//~ UNCHECKED ill-formed
fn init(p: &out Int, n: Int) -> Unit {
    for k in 0..n {
        *p = k;
    };
}
fn main() -> Int {
    let x: Int = uninit;
    init(&mut x, 0);
    x
}
