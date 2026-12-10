// corpus.md §5.K.103 R-par-closure-literal-callee ❌ R-Par: a closure literal a `par` branch hands to a callee writes through the shared `&mut` it captures
// A closure handed on is judged once, at its literal (W-ClosureBorrow clause 5), and that check did not know what the enclosing branches share: its body now sees the captures of shared storage as shared, wherever it runs (decision 779). Data-race monitor.
//~ ERROR R-Par @17
//~ UNCHECKED violation data-race
effect E {
    tail op go() -> Unit;
}
fn call(f: fn() -> Unit) -> Unit {
    f()
}
handler H[th: Threads] for E shared cross {
    tail go() {
        let x = 0;
        let m = &mut x;
        par[th] i in 0..2 {
            call(|| -> Unit {
                *m = 1;
            })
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
