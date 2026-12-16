// corpus.md §5.M.5 A-stderr-try-write-root ✅ The root's `Stderr.try_write` writes its bytes as a `stderr:` trace event and answers `Ok`, a `write` of the empty string is an empty event, and a `try_write` of no bytes (`StderrWrite`'s flush) is no event (decision 4212)
// An empty `write`, a `try_write` of `hi`, then one of nothing: the trace is an empty event and `hi`, and both writes answer `Ok`, so value 2. Pins the flush's exemption to exactly an empty `try_write`: widened to either test the trace has no event, and with the op test turned over it drops the empty `write` and writes the empty `try_write`.
//~ OUTCOME value 2
//~ TRACE stderr:, stderr:hi
fn main[e: Stderr]() -> Int {
    e.write("");
    let b = array_repeat(0u8, 2);
    byte_put(array_view_mut(&mut b), 0usize, 104u8);
    byte_put(array_view_mut(&mut b), 1usize, 105u8);
    let z = array_repeat(0u8, 0);
    let x = match e.try_write(array_view(&b)) { Ok(_) => 1, Err(_) => 0 };
    let y = match e.try_write(array_view(&z)) { Ok(_) => 1, Err(_) => 0 };
    x +% y
}
