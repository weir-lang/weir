// corpus.md §5.W.17 A-canon-bound-stores-arg ✅ A canonical clause stores its `keep` argument through another parameter, which the trait bound's `link` declares

// `LinkInt`'s clause stores the borrow `b` into `*a`'s referent. `link` declares `b` `keep`, so every perform of `link` crosses its arguments, the trait bound's as any handler's (`OpResult::args` is the declaration's, decision 647): an installation's `h.link(&mut s, &x)` makes `s` reach `x` (R-canon-bound-stores-arg-outlives), and the clause is within the bound (decision 748). Value 7.
//~ OUTCOME value 7
struct S: forget { r: &Int }
effect Link<Self_> { tail op link(a: &mut S, b: keep &Self_) -> Unit; }
handler LinkInt for Link<Int> { tail link(a: &mut S, b: &Int) { (*a).r = b } }
canon Link<Int> = LinkInt;
fn main() -> Int {
    let y = 1;
    let x = 7;
    let s = S { r: &y };
    with h = canon Link<Int>[] { h.link(&mut s, &x); };
    *s.r
}
