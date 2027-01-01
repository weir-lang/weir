// corpus.md §5.K.17 A-loan-keep-op-links-two-locals-that-end-together ✅ a `keep` op stores a borrow of one local in the mutex of another, and both end with the block: nothing is used after (R-Escape clause 2, decision 17336)
//~ OUTCOME value 4
struct W: destruct {
    i: Int,
    m: Mutex[Option<&W>],
}
fn link_w[Lock: Lock](a: &W, b: &W) -> Unit {
    Lock.with_lock(&b.m, |p: &mut Option<&W>| -> Unit { *p = Some<&W>(a) })
}
effect Link<T> {
    tail op link(a: keep &T, b: keep &T) -> Unit;
}
handler LinkW[Lock: Lock] for Link<W> shared {
    tail link(a: &W, b: &W) { link_w[Lock](a, b) }
}
fn tie<T>[Link: Link<T> shared](a: &T, b: &T) -> Unit {
    Link.link(a, b);
}
fn main[Lock: Lock]() -> Int {
    with __h1 = LinkW[Lock] {
        let x = W { i: 4, m: mutex<Option<&W>>(None<&W>()) };
        let h = W { i: 5, m: mutex<Option<&W>>(None<&W>()) };
        tie<W>[__h1](&x, &h);
        Lock.with_lock(&h.m, |p: &mut Option<&W>| -> Int {
            match *p {
                Some(r) => r.i,
                None => 0,
            }
        })
    }
}
