// corpus.md §5.K.208 R-init-abort-of-a-with-that-reads-no-value ❌ R-Init: the `on_abort` of a `with` destroys `s`, which nothing gave a value; the handler's body aborts nowhere
// Found by breaking the self-hosted check: without what `idles` (edge.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR R-Init @9
//~ UNCHECKED outcome
struct S: destruct { n: Int }
handler Catch for Throw { raise throw(m: Str) {} }
fn main() -> Int {
    let s: S = uninit;
    with c = Catch {} on_abort { destroy s; };
    0
}
