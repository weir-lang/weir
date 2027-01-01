// corpus.md §5.M.5 A-terminal-root ✅ The root supplies `Terminal`: no stream of a captured run is a terminal, and a program's own handler answers otherwise, since the effect is not root-only (W-Root clause 5)
// The root answers `false` three times; `Tty` answers `true` for stdout alone. Value 0 + 10 + 80 * 1000 = 80010: the captured run has no columns.
//~ OUTCOME value 80010
handler Tty for Terminal { tail stdin() { false } tail stdout() { true } tail stderr() { false } tail columns() { 80 } tail rows() { 24 } }
fn streams[t: Terminal]() -> Int {
    (if t.stdin() { 1 } else { 0 }) +% (if t.stdout() { 10 } else { 0 }) +% (if t.stderr() { 100 } else { 0 }) +% wrap<usize, Int>(t.columns()) *% 1000
}
fn main[t: Terminal]() -> Int {
    let root = streams[t]();
    with u = Tty[]() { root +% streams[u]() }
}
