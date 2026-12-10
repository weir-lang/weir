// corpus.md §5.K.4 R-closure-abort-local ❌ R-Edge A closure's locals lie between its abort point and the outer handler (R-Edge, L_h)

// --- shared setup ---
struct Tok: linear {}
fn finish(t: Tok) -> Unit { discard t }
fn parse[t: Throw](x: Int) -> Int { if x < 0 { t.throw("bad input") } else { x } }
// --- case ---

//~ ERROR R-Edge @12
//~ UNCHECKED violation linear
handler Catch for Throw { raise throw(m: Str) { () } }
fn main() -> Unit { with c = Catch { let f = || -> Unit { let t = Tok {}; let n = parse[c](0 -% 1); finish(t) }; f() } }
//| handler Catch for Throw { raise throw(m: Str) { () } }
//| fn main() -> Unit { with c = Catch { let f = || -> Unit { let t = Tok {}; let n = parse[c](0 - 1); finish(t) }; f() } }
