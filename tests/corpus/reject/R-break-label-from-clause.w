// corpus.md §5.U R-break-label-from-clause ❌ W-Exit
//~ ERROR W-Exit @7

// A label `'l` outside a handler declaration is never in scope inside a clause body (W-Exit).
effect E { tail op ping() -> Unit; }
handler H for E {
    tail ping() { break 'l }
}
fn main() -> Int {
    loop 'l {
        with h = H { h.ping(); break 'l 0 }
    }
}
