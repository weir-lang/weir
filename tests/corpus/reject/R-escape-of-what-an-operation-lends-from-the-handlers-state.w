// corpus.md §5.K.208 R-escape-of-what-an-operation-lends-from-the-handlers-state ❌ R-Escape: `get` lends the field `n` of `h`, and it is stored in `b`, which outlives the `with`, and is its value
// Found by breaking the self-hosted check: with a mutant of `outlived` (escape.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Escape @11
//~ ERROR R-Escape @12
//~ UNCHECKED outcome
effect Rv { once op get() -> &Int; }
handler RvH(n: Int) for Rv { once get() cont k { resume k(&self.n) } }
fn main() -> Int {
    let base = 7;
    let b = &base;
    with h = RvH(3) {
        b = h.get();
        b
    };
    0
}
