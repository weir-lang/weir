// corpus.md §5.M.5 A-stdout-root-kernel ✅ The root supplies `Stdout` to `main`, as it supplies `Stderr`; inside Kernel W, whose root serves `write` as `tail` and runs it to `()` (decision 9222)
// Prints `hi`, then the outcome; the trace is empty.
//~ OUTCOME value ()
fn main[o: Stdout]() -> Unit {
    o.write("hi\n")
}
