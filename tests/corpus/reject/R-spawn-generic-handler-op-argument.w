// corpus.md §5.S.1 R-spawn-generic-handler-op-argument ❌ R-Spawn: a perform hands a clause generic in `S`, which writes behind its state's `S`, a borrow of the node it writes
// The clause takes `p` for storage apart from what `self.s` reaches (R-Spawn clause 15, decision 16500). Unchecked: violation noalias.
//~ ERROR R-Spawn @16
//~ UNCHECKED violation noalias
struct Node: forget copy { v: Int }
effect Cell<S> { tail op bump(s: &S) -> Unit; }
handler RefCell for Cell<Ref[_] Node> { tail bump(s: &Ref[_] Node) { (**s).v = 9 } }
canon Cell<Ref[_] Node> = RefCell;
effect Look { tail op look(p: &Node) -> Int; }
handler L<S: forget portable owned canon(Cell)>(s: &S) for Look shared {
    tail look(p: &Node) { with c = canon Cell<S> { c.bump(self.s) }; (*p).v }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with g = L<Ref[a] Node>(&y) { g.look(&*y) }
}
