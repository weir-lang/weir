// corpus.md §5.U R-terminal-clause-return ❌ R-Conform
//~ ERROR R-Conform @6
//~ UNCHECKED violation terminal-return

// `return ()` has type `!`, which would pass the body-type test of a `terminal` clause while returning normally: exits from a `terminal` clause are rejected explicitly (R-Conform).
handler Quiet for Panic { terminal panic(m: Str) { event("q"); return () } }
fn main() -> Int {
    with q = Quiet { q.panic("oob") };
    0
}
