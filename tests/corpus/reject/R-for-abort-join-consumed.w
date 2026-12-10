// corpus.md §5.K.152 R-for-abort-join-consumed ❌ W-ExplicitDrop: R-for-exit-join-consumed with aborts: `e.op()` may abort to the `with` before the counted `for` with `b` owned and inside it with `b` destroyed
// Abort paths to one `with` join per target, so the entry's are the back edge's, joined with the body's at its `e.op()`; the no-iteration path joins only the back edge's (decision 1480). Unchecked, the first `op` aborts with `b` owned. (kills `src/check/expr.rs` `delete field aborted from struct Flow expression in Checker::check_loop`: W-ExplicitDrop also @12, the `for`)
//~ ERROR W-ExplicitDrop @13
//~ UNCHECKED violation explicit-drop
struct P: destruct { x: Int }
effect E { fallible op op() -> Int; }
handler F for E { fallible op() { if coin() { abort(5) } else { () }; 1 } }
fn f[al: Alloc, fr: Free](n: Int) -> Int {
    let b = new[al] P { x: 1 };
    let r = with e = F {
        let y = e.op();
        for k in 0..n {
            if k == 2 { destroy[fr] b; let z = e.op(); return 1 } else { () };
        };
        destroy[fr] b;
        0
    };
    r
}
fn main[al: Alloc, fr: Free]() -> Int { f[al, fr](3) }
