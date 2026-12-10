// corpus.md §5.K.196 R-mut-gate-box-cell-scope-exit ❌ W-ExplicitDrop: a boxed `Int`, `new[al] (5)`, is never destroyed; unchecked, its scope's exit gives up a box that owes its own destruction, before `main` panics
// (kills `src/interp/drop.rs:282:26: replace match guard obj.boxed with false in M<'a, 'p, 't>::unmet`, as of 84896eb4, under which a boxed cell owed only what its value owes, the scope exit passed and the run ended in the panic)
//~ ERROR W-ExplicitDrop @6
//~ UNCHECKED violation explicit-drop
fn leak[al: Alloc]() -> Unit {
    let b = new[al] (5);
    ()
}
fn main[al: Alloc, p: Panic]() -> Int {
    leak[al]();
    p.panic("after")
}
