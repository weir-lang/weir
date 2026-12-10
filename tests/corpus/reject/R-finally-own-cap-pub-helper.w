// corpus.md §5.P.1 R-finally-own-cap-pub-helper ❌ R-Conform

// As R-finally-own-cap-private-helper with `pub fn boom[j: Job]`, whose declared bound is the default. Ambient monitor. As R-finally-own-cap-private-helper with `pub fn boom`, whose declared bound is the default: the call's A edge to `j` escapes `finally`'s tail context.
//~ ERROR R-Conform @8
//~ UNCHECKED violation ambient
effect Job { raise op fail(m: Str) -> !; }
pub fn boom[j: Job]() -> Unit { j.fail("late") }
handler Sched for Job { raise fail(m: Str) { event(m) } finally[j] { boom[j]() } }
fn main() -> Unit { with j = Sched { () } }
