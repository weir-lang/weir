// corpus.md §5.W.18 A-dyn-supplied-handler-extern ✅ R-Dyn: a boxed closure performs on a supplied capability whose clause calls an extern with no declared row
// The body performs `Lg`, its type's row (R-Dyn clause 2); `LgF`'s clause runs `foreign` as the supplied capability's clause row, which the call takes (clause 8): the `effect-row` monitor holds a box's own code only, not what a clause of an instance made outside it runs (decision 7112). Value 1.
//~ OUTCOME value 1
extern "C" fn poke(a: Int) -> Int { a }
effect Lg { tail op lg(n: Int) -> Int; }
handler LgF for Lg { tail lg(n: Int) { poke(n) } }
fn main[al: Alloc, fr: Free]() -> Int {
    let f = dyn[al] fn[c: Lg] |x: Int| -> Int { c.lg(x) };
    let v = with l = LgF { f[l](1) };
    destroy f;
    v
}
