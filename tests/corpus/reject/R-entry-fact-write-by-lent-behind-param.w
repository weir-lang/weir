// corpus.md §5.K.207 R-entry-fact-write-by-lent-behind-param ❌ R-EntryFact: a clause hands on, by a trait, what an instance it is given lends it, and that writes what a fact names
// The instance has the handle in a field, and the clause's own handler has none (decision 16716).
//~ ERROR R-EntryFact @18
//~ UNCHECKED violation fact
struct Node: forget copy { v: Int }
effect Cell<S> { tail op bump(s: &S) -> Unit; }
handler RefCell for Cell<Ref[_] Node> { tail bump(s: &Ref[_] Node) { (**s).v = 99 } }
canon Cell<Ref[_] Node> = RefCell;
effect Go { tail op go() -> Unit; }
effect View<S> { tail op view() -> &S; }
fn need(x: Int) -> Int requires x < 10 { x }
handler Hd<S: forget portable owned>(s: &S) for View<S> shared { tail view() { self.s } }
handler W<S: forget portable owned canon(Cell)>[v: View<S>]() for Go shared { tail go() { with c = canon Cell<S> { c.bump(v.view()) } } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let p = &*y;
    with v = Hd<Ref[a] Node>(&y) { with g = W<Ref[a] Node>[v]() { if p.v < 10 { g.go(); need(p.v) } else { 0 } } }
}
