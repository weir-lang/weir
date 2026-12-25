// corpus.md §5.K.184 A-loan-closure-writes-past-handle ✅ R-Loan clause 24: a closure writing a node, by a perform on a generic handler or by the handle it captures, ends no borrow of the local holding the handle
// Storage past a handle lends no loan, so `&y`, held by `g`'s state and by `p`, outlives the closures' runs as it does the same writes in their place (decision 16509). Value 10.
//~ OUTCOME value 10
struct Node: forget copy { v: Int }
effect Cell<S> { tail op bump(s: &S) -> Unit; }
handler RefCell for Cell<Ref[_] Node> { tail bump(s: &Ref[_] Node) { (**s).v = 9 } }
canon Cell<Ref[_] Node> = RefCell;
effect Go { tail op go() -> Unit; }
handler W<S: forget portable owned canon(Cell)>(s: &S) for Go shared { tail go() { with c = canon Cell<S> { c.bump(self.s) } } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with g = W<Ref[a] Node>(&y) {
        let f = || -> Unit { g.go() };
        f();
        g.go()
    };
    let p = &y;
    let w = || -> Unit { y.v = (**p).v +% 1 };
    w();
    let k = (**p).v;
    k
}
