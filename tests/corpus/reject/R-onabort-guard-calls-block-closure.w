// corpus.md §5.K.207 R-onabort-guard-calls-block-closure ❌ R-OnAbort: a guard calls a closure that is a block's value, which may abort
// A closure that a block or an `on_abort` answers with has its code's name where it is bound. (decision 16715).
//~ ERROR R-OnAbort @7
//~ UNCHECKED violation cleanup-escape
effect E { fallible op get() -> Int; }
handler F for E { fallible get() { abort(0) } }
fn main() -> Int { with e = F { let a = { || -> Int { e.get() } }; a() on_abort { a(); } } }
