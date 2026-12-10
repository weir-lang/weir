// corpus.md §5.K.2 R-reentry-loan ❌ R-NoReentry

// The callback re-enters `r` while the exclusive `run` clause holds the receiver loan.
//~ ERROR R-NoReentry @8
//~ UNCHECKED violation receiver-loan
effect Run { tail op run(f: fn() -> Unit) -> Unit; }
handler Runner(tag: Int) for Run { tail run(f: fn() -> Unit) { f() } }
fn main() -> Unit { with r = Runner(0) { r.run(|| -> Unit { r.run(|| -> Unit { () }) }) } }
//| with r = Runner { r.run(|| -> Unit { r.run(|| -> Unit { () }) }) }
