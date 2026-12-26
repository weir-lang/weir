// corpus.md §5.W.3 R-entry-fact-clause-writes-behind-lent ❌ R-EntryFact: a call given a capability that lends a handle writes the node behind it
//~ ERROR R-EntryFact @14
//~ UNCHECKED violation fact
struct Node: forget copy { v: Int }
effect Cell<S> { tail op bump(s: &S) -> Unit; }
handler RefCell for Cell<Ref[_] Node> { tail bump(s: &Ref[_] Node) { (**s).v = 99 } }
canon Cell<Ref[_] Node> = RefCell;
effect View<S> { tail op view() -> &S; }
fn need(x: Int) -> Int requires x < 10 { x }
handler Hd<S: forget portable owned>(s: &S) for View<S> shared { tail view() { self.s } }
fn vf<S: forget portable owned canon(Cell)>[v: View<S>]() -> Unit { with c = canon Cell<S> { c.bump(v.view()) } }
fn main[al: Alloc]() -> Int {
    let acc = 0; let a = arena[al](); let y = alloc_ref(a, Node { v: 1 }); let a2 = arena[al](); let z = alloc_ref(a2, Node { v: 1 });
    let p = &*y; with v = Hd<Ref[a] Node>(&y) { if p.v < 10 { vf<Ref[a] Node>[v](); acc = need(p.v); } else { () };  };
     acc
}
