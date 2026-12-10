// corpus.md §5.K.48 R-pub-rt-callback-alloc-diverge ❌ R-Bound: a closure passed to a `realtime` function allocates through `al`; in a `pub` function both the divergence `al`'s ops may bring and the clause row they may run are the function's to declare away (`al: Alloc terminates row {…}`), at the parameter, and `main`'s root `Alloc` does not satisfy what `relay` needs of it
// (kills `src/check/calls.rs:2045:39: replace match guard n.key() == DIVERGE with false in Checker<'p>::callback_residual`) a closure's `diverge` is blamed on its causes (`diverge_why`), here `al`'s possibly diverging ops: in a `pub` function that is R-Bound at the parameter, not an R-Residual the limit cannot remove. `realtime`'s names admit the allocation itself, so `al`'s clause row is narrowed by inference too (R-BoundSupply clause 2 at the closure), and the root `Alloc` `main` supplies, `{heap, block, halt}`, is R-Bound at its call.
//~ ERROR R-Bound @9
//~ ERROR R-Bound @13
//~ UNCHECKED violation effect-row
struct V: forget { x: Int }
fn render(acc: &mut Int, f: fn(Int) -> Int) -> Unit within realtime { *acc = f(*acc) }
pub fn relay[
    al: Alloc
](acc: &mut Int) -> Unit {
    render(acc, |x: Int| -> Int { let b = new[al] V { x: x }; let r = b.x; forget b; r })
}
fn main[al: Alloc]() -> Int { let a: Int = 1; relay[al](&mut a); a }
//| pub fn relay(acc: &mut Int) with al: Alloc { render(acc, |x: Int| -> Int { … new V { x: x } … }) }   // declare `al: Alloc terminates row {names any ground {halt}}`
