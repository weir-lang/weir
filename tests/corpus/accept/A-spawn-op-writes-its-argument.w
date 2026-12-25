// corpus.md §5.S.1 A-spawn-op-writes-its-argument ✅ R-Spawn: an op whose clause writes behind the one argument it is handed, or destroys it, its glue writing there
// The clause sees its op's parameter types, and its `with` judged what it writes against them, as a call judges a callee's (R-Spawn clause 25, decision 16508): the perform hands it no storage it takes for another.
//~ OUTCOME value 18
struct Node: forget copy { v: Int }
effect Cell<S> { tail op bump(s: &S) -> Unit; }
handler RefCell for Cell<Ref[_] Node> { tail bump(s: &Ref[_] Node) { (**s).v = 9 } }
canon Cell<Ref[_] Node> = RefCell;
effect Put<S> { tail op put(s: &S) -> Unit; }
handler HP<A: forget portable owned, S: forget portable owned canon(Cell)>(q: &A) for Put<S> shared { tail put(s: &S) { let q = self.q; with c = canon Cell<S> { c.bump(s) } } }
struct G<T: forget portable owned canon(Cell)>: destruct { t: T } drop { with c = canon Cell<T> { c.bump(&self.t) } }
effect Eat<T: destruct> { tail op eat(t: T) -> Unit; }
handler HE<T: destruct portable owned> for Eat<T> shared { tail eat(t: T) { destroy t } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let b = arena[al]();
    let z = alloc_ref(b, Node { v: 1 });
    with g = HP<Ref[a] Node, Ref[b] Node>(&y) { g.put(&z) };
    with e = HE<G<Ref[a] Node>> { e.eat(G<Ref[a] Node> { t: y }) };
    y.v +% z.v
}
