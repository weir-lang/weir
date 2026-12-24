// corpus.md §5.K.184 A-store-referent-type-apart-self ✅ R-Store clause 5: a clause handing `&mut self.p` beside a borrow of its own local stores none in the state, typed by the place the borrow lands in
// `self.p: P` holds a `&Bool`, which points at no part of the local `Int`.
//~ OUTCOME value 7
struct P: forget { src: &Bool, n: Int }
effect Do { tail op go() -> Int; }
fn touch(p: &mut P, i: &Int) -> Unit { (*p).n = *i; }
handler H(mut p: P) for Do { tail go() { let i = 7; touch(&mut self.p, &i); self.p.n } }
fn main() -> Int {
    let z = true;
    with c = H(P { src: &z, n: 0 }) { c.go() }
}
