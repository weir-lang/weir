// corpus.md §5.K.22 A-glue-borrow-through-field-deref ✅ Drop glue borrows `(*self.r).n`, behind the borrow field `r`, then moves `self.a` out: the borrow depends on what `r` borrows, not on the fields glue owns (decision 283)
//~ OUTCOME value ()
//~ TRACE inner, two
struct Inner: destruct { n: Int } drop { event("inner") }
struct H: forget { n: Int }
struct Pair: destruct { a: Inner, r: &H } drop {
    let p = &(*self.r).n;
    let x = self.a;
    destroy x;
    if *p == 2 { event("two") } else { event("other") }
}
fn main() -> Unit { let h = H { n: 2 }; let o = Pair { a: Inner { n: 1 }, r: &h }; destroy o }
