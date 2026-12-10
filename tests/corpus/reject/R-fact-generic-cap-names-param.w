// corpus.md §5.W.1 R-fact-generic-cap-names-param ❌ R-EntryFact: a capability whose effect names the type parameter of a value beside an `&mut` argument can keep the borrow through it
// `hand`'s `s: Stash<T>` names `T`, so `put` is handed `x: T` and its `keep` parameter may store `v` through it: `&mut b` is lent past the call and no fact names `b.len` from then on (decision 1030). Run unchecked, the handler stores the borrow in `slot`, whose write sets `b.len` to 0 before `get` is entered.
//~ ERROR R-EntryFact @21
//~ UNCHECKED violation fact
struct S: forget {
    len: usize,
}
effect Stash<T> { tail op put(dst: T, src: keep &mut S) -> Unit; }
handler H for Stash<&mut Option<&mut S>> {
    tail put(dst: &mut Option<&mut S>, src: &mut S) { *dst = Some<&mut S>(src); }
}
fn get(v: &S, i: usize) -> usize requires i < v.len { i }
fn hand<T>[s: Stash<T>](v: &mut S, x: T) -> Unit { s.put(x, v) }
fn main() -> usize {
    let b = S { len: 4usize };
    with s = H {
        let slot: Option<&mut S> = None<&mut S>();
        if 2usize < b.len {
            hand<&mut Option<&mut S>>[s](&mut b, &mut slot);
            match slot { Some(p) => { p.len = 0usize; }, None => {} };
            get(&b, 2usize)
        } else { 0usize }
    }
}
