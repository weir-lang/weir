// corpus.md §5.U R-terminal-return-through-with ❌ R-Conform
//~ ERROR R-Conform @8
//~ UNCHECKED violation terminal-return

// `return ()` inside a `with` installed in a `terminal` clause runs `finally` and then returns from the `terminal` clause: rejected by R-Conform, and the interpreter fires terminal-return.
effect E { tail op ping() -> Unit; }
handler H for E { tail ping() { () } finally { event("fin") } }
handler Quiet for Panic { terminal panic(m: Str) { with h = H { h.ping(); return () } } }
fn main() -> Int {
    with q = Quiet { q.panic("oob") };
    0
}
