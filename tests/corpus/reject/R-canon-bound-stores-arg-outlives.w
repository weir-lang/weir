// corpus.md §5.W.17 R-canon-bound-stores-arg-outlives ❌ R-Escape
//~ ERROR R-Escape @15

// A-canon-bound-stores-arg with `x` declared inside the installation: the trait bound's `link` declares `b` `keep`, so the installation sees `s` reach `x`, which ends with its block before `*s.r` reads it (decision 748). Unchecked, `*s.r` reads `x` after its scope (borrow-liveness monitor).
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
effect Link<Self_> { tail op link(a: &mut S, b: keep &Self_) -> Unit; }
handler LinkInt for Link<Int> { tail link(a: &mut S, b: &Int) { (*a).r = b } }
canon Link<Int> = LinkInt;
fn main() -> Int {
    let y = 1;
    let s = S { r: &y };
    with h = canon Link<Int>[] {
        let x = 7;
        h.link(&mut s, &x);
    };
    *s.r
}
