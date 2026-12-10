// corpus.md §5.W A-panic-bounds-halts ✅ R-PanicSite: `panic_bounds[p](i, len)` performs `p.panic("index out of bounds")`, and under the root's `Panic` the halt names the index and the length (decision 4442)
// A catching handler's clause receives the plain message (its event), since a `Str` is static; the root's halt formats the values, as `weir_rt_fatal_bounds` does natively.
//~ OUTCOME halt "index out of bounds: the len is 3 but the index is 5"
//~ TRACE index out of bounds, fatal:index out of bounds: the len is 3 but the index is 5
handler CatchPanic for Panic {
    raise panic(m: Str) { event(m); 0 }
}
fn at[p: Panic](i: usize, len: usize) -> Int {
    if i < len { 1 } else { panic_bounds[p](i, len) }
}
fn main[pn: Panic]() -> Int {
    let caught = with p = CatchPanic { at[p](5usize, 3usize) };
    let fine = at[pn](0usize, 3usize);
    caught +% fine +% at[pn](5usize, 3usize)
}
