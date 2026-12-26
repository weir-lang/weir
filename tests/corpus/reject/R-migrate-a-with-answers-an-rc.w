// corpus.md §5.K.208 R-migrate-a-with-answers-an-rc ❌ R-Migrate, W-ExplicitDrop: the body waits under `WorkStealing`, so it may end in another thread than it began in, and what the `with` answers, an `Rc`, goes with it; `r` is owed its `destroy`
// Found by breaking the self-hosted check: with a mutant of `Judge::suspends` (migrate.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Migrate @7
//~ ERROR W-ExplicitDrop @7
//~ UNCHECKED violation explicit-drop
fn main[al: Alloc]() -> Int {
    let r = with io = WorkStealing { io.readable(); rc[al](1) };
    0
}
