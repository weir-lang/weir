// corpus.md §5.M.5 A-terminal-root ✅ The root supplies `Terminal`: no stream of a captured run is a terminal, and a program's own handler answers otherwise, since the effect is not root-only (W-Root clause 5)
// The root answers `false` three times; `Tty` answers `true` for stdout alone. Value 0 + 10 = 10.
//~ OUTCOME value 10
handler Tty for Terminal { tail stdin() { false } tail stdout() { true } tail stderr() { false } }
fn streams[t: Terminal]() -> Int {
    (if t.stdin() { 1 } else { 0 }) +% (if t.stdout() { 10 } else { 0 }) +% (if t.stderr() { 100 } else { 0 })
}
fn main[t: Terminal]() -> Int {
    let root = streams[t]();
    with u = Tty[]() { root +% streams[u]() }
}
