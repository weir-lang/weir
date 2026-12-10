// corpus.md §5.K.149 A-for-reassign-initialised ✅ R-Init: R-for-init-empty-range's neighbour: `x` is initialised before the loop and reassigned in it, so it holds a value after it on every path
// Value f(0) + f(2) = 1 + 10 = 11.
//~ OUTCOME value 11
fn f(n: Int) -> Int {
    let x = 1;
    for k in 0..n {
        x = 10;
    };
    x
}
fn main() -> Int { f(0) +% f(2) }
//| let x = 1;
//| for _ in 0..n { x = 10; }
//| x
