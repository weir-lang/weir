// corpus.md §5.U R-continue-outside-loop ❌ W-Exit
//~ ERROR W-Exit @6

// `continue` outside any enclosing `loop` is W-Exit.
fn main() -> Int {
    continue;
    0
}
