// corpus.md §5.K.1 R-finally-closure-moves-linear-field ❌ W-Move a closure in `finally` moving a linear `self` field out

// `finally`'s fields are nodes a closure captures by reference, as it captures the locals it names: moving one inside the closure is W-Move (`may_consume`). The closure's own check saw no fields and judged `self.l` as a clause's handler state, reporting R-Linear (decision 821). Static only: the call runs the move once.
//~ ERROR W-Move @11
struct L: linear { n: Int }
effect E { tail op get() -> Int; }
handler H(l: L) for E {
    tail get() { self.l.n }
    finally[c] {
        let f = || -> Unit {
            let x = self.l;
            discard x
        };
        f()
    }
}
fn main() -> Int {
    with h = H(L { n: 1 }) { h.get() }
}
