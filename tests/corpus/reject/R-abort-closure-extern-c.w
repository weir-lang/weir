// corpus.md §5.L.3 R-abort-closure-extern-c ❌ R-FFI-Unwind

// A closure written in the clause carries its `abort`, which cannot cross a plain "C" frame (foreign-unwind monitor). A closure written in the clause carries the clause's `abort` as its own A edge, which cannot cross a plain "C" frame.
//~ ERROR R-FFI-Unwind @8
//~ UNCHECKED violation foreign-unwind
effect E { fallible op op() -> Int; }
extern "C" fn call(f: fn() -> Int) -> Int { f() }
handler F for E { fallible op() { let f = || -> Int { abort(5) }; call(f) } }
fn main() -> Int { with e = F { e.op() } }
//| fallible op() { let f = || -> Int { abort(5) }; call(f) }   // extern "C" fn call
