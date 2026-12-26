// corpus.md §5.K.207 R-par-write-behind-a-capability-result ❌ R-Par: both branches write behind `S` what an op of a capability the handler was given hands out
// A capability reaches the storage its ops hand out (R-Spawn clause 25), and the branches share it. Found by an adversary of the self-hosted checker.
//~ ERROR R-Par @16
//~ UNCHECKED violation data-race
struct Node: forget copy { v: Int }
effect Cell<S> { tail op bump(s: &S) -> Unit; }
handler RefCell for Cell<Ref[_] Node> { tail bump(s: &Ref[_] Node) { (**s).v = 99 } }
canon Cell<Ref[_] Node> = RefCell;
effect Look<S> { tail op look(s: &S) -> Int; }
handler RefLook for Look<Ref[_] Node> { tail look(s: &Ref[_] Node) { (**s).v } }
canon Look<Ref[_] Node> = RefLook;
effect Go { tail op go() -> Unit; }
struct Wr<S: forget portable owned>: forget { i: S }
effect View<S> { tail op view() -> &S; }
handler HV<S: forget portable owned>(s: &S) for View<S> shared { tail view() { self.s } }
handler H<S: forget portable owned canon(Cell, Look)>[th: Threads, v: View<S>]() for Go shared cross { tail go() { par[th] ix in 0..2 { if ix == 0 { with c = canon Cell<S> { c.bump(v.view()) } } else { with c = canon Cell<S> { c.bump(v.view()) } } } } }
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al](); let y = alloc_ref(a, Node { v: 1 }); let z = alloc_ref(a, Node { v: 1 }); let w = Wr<Ref[a] Node> { i: y };
    with v = HV<Ref[a] Node>(&y) { with g = H<Ref[a] Node>[th, v]() { g.go() } };
    y.v
}
