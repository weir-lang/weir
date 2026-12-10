// corpus.md §5.K.196 R-mut-gate-box-array-scope-exit ❌ W-ExplicitDrop: a boxed `Array[2] Int` is never destroyed; unchecked, its scope's exit gives up a box that owes its own destruction, before `main` panics
// (kills `src/interp/drop.rs:289:35: replace match guard obj.boxed with false in M<'a, 'p, 't>::unmet`, as of 84896eb4, under which a boxed array owed only what its elements owe, the scope exit passed and the run ended in the panic)
//~ ERROR W-ExplicitDrop @6
//~ UNCHECKED violation explicit-drop
fn leak[al: Alloc]() -> Unit {
    let b = new[al] ([1, 2]);
    ()
}
fn main[al: Alloc, p: Panic]() -> Int {
    leak[al]();
    p.panic("after")
}
