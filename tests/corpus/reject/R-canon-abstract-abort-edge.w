// corpus.md §5.W.17 R-canon-abstract-abort-edge ❌ R-Bound

// `Decode`'s op is `fallible`, so the trait bound's clause may abort through the installation's `t`: `h.decode(n)` takes an A edge with `g`, a live `destruct` value, unguarded (R-Canon clause 4, W-ExplicitDrop). `dec` is `pub`, so it is checked under its declared bounds, and R-Bound names the guard or the narrower bound that would admit it, whichever handler `canon Decode<T>` resolves to. Static only.
// --- shared setup ---
effect Decode<Self_> { fallible op decode(n: Int) -> Self_ row { Throw }; }
struct G: destruct { n: Int } drop { event("g") }
// --- case ---
//~ ERROR R-Bound @9
pub fn dec<T: canon(Decode)>[t: Throw](n: Int) -> T {
    let g = G { n: 0 };
    let x = with h = canon Decode<T>[t] { h.decode(n) };
    destroy g;
    x
}
fn main() -> Int { 0 }
