// corpus.md §5.L.4 R-op-result-state-helper ❌ R-Escape

// As R-op-result-state-escape through `fn peek[e: E]() -> &Int { e.get() }`: the helper's summary says its result borrows `e`'s state (object-liveness monitor).
//~ ERROR R-Escape @9
//~ UNCHECKED violation object-liveness
effect E { tail op get() -> &Int; }
handler H(x: Int) for E { tail get() { &self.x } }
fn peek[e: E]() -> &Int { e.get() }
fn main() -> Int { let r = with e = H(5) { peek[e]() }; *r }
