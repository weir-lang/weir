// corpus.md §5.P.1 R-finally-own-cap-private-helper ❌ R-Conform

// `handler Sched for Job { raise fail(m: Str) { event(m) } finally[j] { boom[j]() } }` with the private `fn boom[j: Job]() -> Unit { j.fail("late") }`. `boom`'s body checks under its default bound, so nothing narrows; the summary of the call for the supplied `raise` signature has an A edge to `j`'s own level, which escapes `finally`'s tail context. Unchecked, the abort reaches the root with no active handler (ambient monitor, §8.14).
//~ ERROR R-Conform @8
//~ UNCHECKED violation ambient
effect Job { raise op fail(m: Str) -> !; }
fn boom[j: Job]() -> Unit { j.fail("late") }
handler Sched for Job { raise fail(m: Str) { event(m) } finally[j] { boom[j]() } }
fn main() -> Unit { with j = Sched { () } }
