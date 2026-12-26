// corpus.md §5.W.3 R-entry-fact-clause-runs-glue ❌ R-EntryFact: a clause destroys a value of a type parameter, whose glue writes the node
//~ ERROR R-EntryFact @14
//~ UNCHECKED violation fact
struct Node: forget copy { v: Int }
effect Cell<S> { tail op bump(s: &S) -> Unit; }
handler RefCell for Cell<Ref[_] Node> { tail bump(s: &Ref[_] Node) { (**s).v = 99 } }
canon Cell<Ref[_] Node> = RefCell;
effect Go { tail op go() -> Unit; }
fn need(x: Int) -> Int requires x < 10 { x }
struct G<T: forget portable owned canon(Cell)>: destruct { t: T } drop { with c = canon Cell<T> { c.bump(&self.t) } }
handler W1<T: destruct portable owned>(mut o: Option<T>) for Go destruct { tail go() { let o = replace(&mut self.o, None<T>()); match o { Some(x) => { destroy x }, None => () } } finally { match self.o { Some(x) => { destroy x }, None => () } } }
fn main[al: Alloc]() -> Int {
    let acc = 0; let a = arena[al](); let y = alloc_ref(a, Node { v: 1 }); let a2 = arena[al](); let z = alloc_ref(a2, Node { v: 1 });
    let p = &*y; with g = W1<G<Ref[a] Node>>(Some<G<Ref[a] Node>>(G<Ref[a] Node> { t: y })) { if p.v < 10 { g.go(); acc = need(p.v); } else { () };  };
     acc
}
