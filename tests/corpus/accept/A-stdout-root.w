// corpus.md §5.M.5 A-stdout-root ✅ The root supplies `Stdout`: `write` and `write_bytes` reach the run's standard output, which `weir run` prints before the outcome (decision 4030)
// Prints `hi` and `ab`, then the outcome; the trace is empty.
//~ OUTCOME value 0
fn main[o: Stdout]() -> Int {
    o.write("hi\n");
    let b = array_repeat(0u8, 2);
    byte_put(array_view_mut(&mut b), 0usize, 97u8);
    byte_put(array_view_mut(&mut b), 1usize, 98u8);
    o.write_bytes(array_view(&b));
    0
}
