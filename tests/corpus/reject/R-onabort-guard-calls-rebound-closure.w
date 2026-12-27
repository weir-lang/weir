// corpus.md §5.K.207 R-onabort-guard-calls-rebound-closure ❌ R-OnAbort: a guard calls `a`, bound by `let a = a` to the closure of that name around it
// A name is bound once what it is bound to was read. (decision 16715).
//~ ERROR R-OnAbort @7
//~ UNCHECKED violation cleanup-escape
effect E { fallible op get() -> Int; }
handler F for E { fallible get() { abort(0) } }
fn main() -> Int { with e = F { let a = || -> Int { e.get() }; let a = a; e.get() on_abort { a(); } } }
