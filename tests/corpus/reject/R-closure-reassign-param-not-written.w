// corpus.md §5.L.4 R-closure-reassign-param-not-written ❌ W-ClosureBorrow
// The inner closure re-points the outer closure's borrow parameter `p`; that writes the local `p`, not `*p`, so handing `p` to `apply_arg` beside the closure hands no writer of what `p` reaches, and R-Spawn has nothing to report. Closure writes are recorded by local, not by name: the referent `*p` shares `p`'s name, which made it look written (decision 456). The store of `y` into `p` is still W-ClosureBorrow.
//~ ERROR W-ClosureBorrow @7
fn apply_arg(g: fn(&Int) -> Int, x: &Int) -> Int { g(x) }
fn main() -> Int {
    let base = 5;
    apply_arg(|p: &Int| -> Int { apply_arg(|y: &Int| -> Int { p = y; *p }, p) }, &base)
}
