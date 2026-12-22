// corpus.md §5.K.68 A-dead-counted-body-typed ✅ W-Type: a counted `for` and a `par` on a dead path have their bodies checked: the loop and the `with` in them have types
// Only the check knows the branch never runs, so native code lowers it, reading the type of each `loop` and `with` (`Index::checked_ty`). A body skipped because its path was dead had none, and `weir build` refused what `weir run` ran (decision 15976).
//~ OUTCOME value 3
effect E { tail op e() -> Int; }
handler H for E { tail e() { 1 } }
effect Q { tail op q(v: Bool) -> Int; }
handler Par[th: Threads] for Q shared cross {
    tail q(v: Bool) {
        if (if v { false } else { false }) {
            par[th] i in 0..2 { let x = with h = H { h.e() }; let y = loop { break x }; () }
        } else {
            ()
        };
        3
    }
}
fn f(v: Bool) -> Int {
    if (if v { false } else { false }) {
        for i in 0..2 { let x = loop { break i }; let y = with h = H { h.e() +% x }; () }
    } else {
        ()
    };
    3
}
fn main[th: Threads]() -> Int { let a = f(coin()); with p = Par[th] { p.q(a == 3) } }
