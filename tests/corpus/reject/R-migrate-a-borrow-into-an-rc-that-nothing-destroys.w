// corpus.md §5.K.208 R-migrate-a-borrow-into-an-rc-that-nothing-destroys ❌ R-Migrate, W-ExplicitDrop: `r22` borrows what the counted `c21` holds, and the task may wake on another thread; `c21` is never destroyed
// Found by breaking the self-hosted check: with a mutant of `counts` (moves.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Migrate @8
//~ ERROR W-ExplicitDrop @8
//~ UNCHECKED violation migration
struct P: forget copy { x: Int }
fn main[alloc: Alloc]() -> Int { with mv = WorkStealing {
    let x24 = { let c21 = rc[alloc](P { x: 7 }); let r22 = &(*c21).x; mv.readable(); *r22 };
    x24
} }
