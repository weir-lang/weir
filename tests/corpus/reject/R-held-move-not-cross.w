// corpus.md §5.K.146 R-held-move-not-cross ❌ R-Held: a `move(…)` list on a closure literal handed as a `held` argument of an op whose handler is not `cross`
// `Drop` is not `cross`, so its clause makes no task of `f`: it drops it, and the moved linear `t` is never consumed (decision 1130). R-held-move-not-held-arg binds the literal to a local; here it is handed to a `held` parameter, which only a `cross` handler's clause makes a task. (kills `src/check/calls.rs` `replace && with ||` in `Checker::check_perform`'s `held_lits` filter, both `cross || p.held && …`, which takes any `held` closure argument, and `cross && p.held || matches!(…)`, which takes any closure argument)
//~ ERROR R-Held @15
//~ UNCHECKED violation linear
struct Tok: linear { n: Int }
effect Go {
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Drop for Go {
    tail spawn(f: fn() -> Unit) { () }
}
fn main() -> Int {
    let t = Tok { n: 1 };
    with g = Drop {
        g.spawn(move(t on_abort { discard t }) || -> Unit { discard t })
    };
    0
}
