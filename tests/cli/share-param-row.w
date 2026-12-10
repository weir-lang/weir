// R-Bound in a `pub fn` whose parameter is supplied where `portable` is declared (decision 6193):
// the note tells it to write `portable` (the component missed, not `shared`) in its row.
effect Log { tail op log(x: Int) -> Unit; }
handler Sink for Log shared { tail log(x: Int) { () } }
fn go[l: Log portable]() -> Unit { l.log(1) }
pub fn f[l: Log]() -> Unit { go[l]() }
fn main() -> Int { with s = Sink { f[s]() }; 1 }
