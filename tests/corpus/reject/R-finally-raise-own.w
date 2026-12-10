// corpus.md §5.K.2 R-finally-raise-own ❌ R-Conform

// `finally` runs after the delimiter is gone, so an abort to `j` from there escapes a tail-kind context.
//~ ERROR R-Conform @7
//~ UNCHECKED violation ambient
effect Job { raise op fail(m: Str) -> !; }
handler Sched for Job { raise fail(m: Str) { event(m) } finally[j] { j.fail("late") } }
fn main() -> Unit { with j = Sched { () } }
//| handler Sched for Job { raise fail(m: Str) { event(m) } finally { j.fail("late") } }
