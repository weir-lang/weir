// corpus.md §5.K.149 A-for-init-read-in-body ✅ R-Init: R-for-init-empty-range's neighbour: each iteration initialises `x` and reads it only inside the body, which no join reaches uninitialised
// `x` holds no value to destroy, so writing it again on the next iteration is no R-Init (clause 3). Value 1 + 2 + 3 = 6.
//~ OUTCOME value 6
fn f(n: Int) -> Int {
    let x: Int = uninit;
    let acc = 0;
    for k in 0..n {
        x = k +% 1;
        acc = acc +% x;
    };
    acc
}
fn main() -> Int { f(3) }
//| let x: Int;
//| let acc = 0;
//| for k in 0..n { x = k + 1; acc += x; }
//| acc
