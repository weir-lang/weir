// corpus.md §5.K.208 R-conform-a-guard-of-a-tail-clause-suspends ❌ R-Conform: the clause of `go` answers in `tail` form, and the `on_abort` block in it waits with no `shield`: the S edge escapes a `tail` clause
// Found by breaking the self-hosted check: with a mutant of `suspending` (conform.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Conform @7
//~ UNCHECKED outcome
effect E { fallible op fail() -> Unit; }
effect Hx { fallible op go() -> Unit; }
handler H[e: E, mv: Io] for Hx shared { tail go() { e.fail() on_abort { mv.readable(); } } }
fn main() -> Int { 0 }
