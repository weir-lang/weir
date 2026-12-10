// corpus.md §5.L.3 A-abort-closure ✅ R-Edge

// A closure carrying the clause's `abort` is called where nothing live needs a guard (`value 5`).
//~ OUTCOME value 5
effect E { fallible op op() -> Int; }
handler F for E { fallible op() { let f = || -> Int { abort(5) }; f() } }
fn main() -> Int { with e = F { e.op() } }
