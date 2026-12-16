// corpus.md §5.M.5 A-stdin-root-at-end ✅ The root supplies `Stdin`: in the simulated world the input is at its end, so `read` and `read_line` answer `Ok(0)` and write nothing (decision 4502)
// Both reads find no bytes; the buffer keeps its 7. Value 0 + 0 + 7 = 7.
//~ OUTCOME value 7
fn main[i: Stdin, p: Panic]() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    byte_set[p](array_view_mut(&mut b), 0, 7u8);
    let n = match i.read(array_view_mut(&mut b)) { Ok(n) => wrap<usize, Int>(n), Err(e) => 100 };
    let m = match i.read_line(array_view_mut(&mut b)) { Ok(n) => wrap<usize, Int>(n), Err(e) => 100 };
    n +% m +% from<u8, Int>(byte_at[p](array_view(&b), 0))
}
