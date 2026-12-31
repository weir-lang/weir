// corpus.md §5.L A-spawn-clause-portable-par-twice ✅ a `cross` handler runs a `portable` callback parameter in a `par` over two branches: its perform site judged it as code that may run beside itself (value 0)
// Decision 6412's neighbour: the `spawn` clause runs its argument once beside the code that started it, which its perform site assumed (R-Held clause 1, R-Spawn clause 19).
//~ OUTCOME value 0
effect Run { tail op run(f: fn() -> Unit within edges {} portable) -> Unit; }
handler R[th: Threads] for Run shared cross {
    tail run(f: fn() -> Unit portable) { par[th] i in 0..2 { f() } }
}
fn main[th: Threads]() -> Int {
    let b = 0;
    with m = R[th] {
        m.run(|| -> Unit { () })
    };
    b
}
