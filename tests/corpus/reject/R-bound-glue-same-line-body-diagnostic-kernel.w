// corpus.md §5.P R-bound-glue-same-line-body-diagnostic-kernel ❌ R-Bound

// `g` destroys an `S`, whose glue needs `d.o: linear`, twice on one line, each R-Bound with the same message: through `h`, a handler `g` installs (a fixed fact, so a body diagnostic), and through its own `c` (its bound's component, so it narrows `c.o: linear`). Each failure emits by its own blamed fact (R-Bound clause 10, decision 3890), as when the two statements are on two lines, so `main`'s `g[h]` with a `once` `o` is R-Bound at the call. Unchecked, the glue's `cancel` escapes it (cleanup-escape monitor). Found by `model-frag-diff`, seed 18092.
//~ ERROR R-Bound @10
//~ ERROR R-Bound @11
//~ UNCHECKED violation cleanup-escape
effect E { once op o() -> Unit; }
struct S: destruct {} drop[d: E] { d.o() }
handler H for E { once o() cont k { cancel k; () } }
fn g[c: E]() -> Unit { with h = H { let s = S {}; destroy[h] s }; let t = S {}; destroy[c] t }
fn main() -> Unit { with h = H { g[h]() } }
