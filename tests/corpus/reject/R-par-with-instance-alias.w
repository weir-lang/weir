// corpus.md §5.K.103 R-par-with-instance-alias ❌ R-Par: a `with` in a `par` branch installs a handler holding the branch's alias of the shared `&mut`, whose clause writes through it
// An instance's clauses run where its ops are performed: what they write through its fields is compared by the storage it reaches, not by the instance's node, declared in the branch (decision 779). Data-race monitor.
//~ ERROR R-Par @23
//~ ERROR R-Par @24
//~ UNCHECKED violation data-race
effect E {
    tail op go() -> Unit;
}
effect W {
    tail op put() -> Unit;
}
handler HW(mut p: &mut Int) for W {
    tail put() {
        *self.p = 1;
    }
}
handler H[th: Threads] for E shared cross {
    tail go() {
        let x = 0;
        let m = &mut x;
        par[th] i in 0..2 {
            let mz = m;
            with w = HW(mz) {
                w.put()
            }
        };
        ()
    }
}
fn main[th: Threads]() -> Int {
    with e = H[th] {
        e.go();
        0
    }
}
