// corpus.md §5.K.149 R-for-init-empty-range ❌ R-Init: a counted `for` initialises `x`, but runs no iteration over `0..0`, so `x` is read uninitialised after it
// The Rust differential's rust-lang/rust tests/ui/borrowck/borrowck-for-loop-uninitialized-binding.rs (E0381) in Weir: the loop ended on its back edge's initialisation, where `x` is set, so `return x` passed and the run read no value (decision 8720). Now the loop ends on its entry joined with its back edge, where `x` is uninitialised; `while` and `loop` already joined so.
//~ ERROR R-Init @10
//~ UNCHECKED ill-formed
fn f() -> Int {
    let x: Int = uninit;
    for _ in 0..0 {
        x = 10;
    };
    return x
}
fn main() -> Int { f() }
//| let x: Int;
//| for _ in 0..0 { x = 10; }
//| return x
