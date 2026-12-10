// corpus.md §5.W.25 A-array-literal-exit-element ✅ W-Type: an exit with no operand may be an array literal's last element, so `return` before `]` parses and prints back (the generator's round trip found `[(), return]` misread; decision 4566)
// `f` returns at its literal's second element, before the array exists; `main` answers 7.
//~ OUTCOME value 7
fn f() -> Unit {
    let b = [(), return];
}
fn main() -> Int {
    f();
    7
}
