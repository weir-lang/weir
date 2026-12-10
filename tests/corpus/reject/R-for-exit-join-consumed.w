// corpus.md §5.K.152 R-for-exit-join-consumed ❌ W-ExplicitDrop: an exit to an outer loop taken before a counted `for` with `b` owned, and one inside it with `b` destroyed, join at the outer loop's end
// The exits the entry recorded are the back edge's too, joined with the body's where it took them; the path that runs no iteration joins only the back edge's (decision 1480), or the loop would join the entry's `break 'o` with them again, at the loop. Unchecked, `f(true, 3)` breaks with `b` owned. (kills `src/check/expr.rs` `delete field exits from struct Flow expression in Checker::check_loop`: W-ExplicitDrop also @10, the `for`)
//~ ERROR W-ExplicitDrop @11
//~ UNCHECKED violation explicit-drop
struct P: destruct { x: Int }
fn f[al: Alloc, fr: Free](c: Bool, n: Int) -> Int {
    let b = new[al] P { x: 1 };
    loop 'o {
        if c { break 'o } else { () };
        for k in 0..n {
            if k == 2 { destroy[fr] b; break 'o } else { () };
        };
        destroy[fr] b;
        break 'o
    };
    0
}
fn main[al: Alloc, fr: Free]() -> Int { f[al, fr](true, 3) }
