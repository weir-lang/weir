// corpus.md §5.K.24 R-owner-empty-backing-owner-destroyed ❌ R-Escape
// An arena backed by `a.alloc` outlives `a`: nothing was allocated through it, but its release at the end of `main`'s block goes through its backing and is a use of a dead owner, even when it holds nothing (R-Owner clause 5, R-Escape clause 6). Rewritten over a region owner from the budget case R-retire-from-empty-owner-destroyed (decision 632), whose budget held `a.free` with nothing retired.
//~ ERROR R-Escape @9
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = with a { arena[a.alloc]() };
    destroy a;
    0
}
