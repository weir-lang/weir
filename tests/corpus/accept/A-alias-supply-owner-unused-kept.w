// corpus.md §5.J A-alias-supply-owner-unused-kept ✅ a function within `{ Signal }` reads a pool over the root `Alloc` and neither allocates nor releases through it
// The alias does not admit `Alloc`, and the callee runs no refill or release through the pool, so the pool's backing is not supplied to it (R-BoundSupply clauses 1, 2). Rewritten over a pool from the budget case A-alias-supply-budget-kept, whose callee retired into a budget without running its reclaimer. Value 1.
//~ OUTCOME value 1
limit soft = names only {Signal} ground {};
fn cb(p: &mut Pool[Int], g: Gen[p] Int) -> Int within soft { if gen_live(*p, g) { 1 } else { 0 } }
fn main[al: Alloc]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, 7);
    let n = cb(&mut p, g);
    destroy p;
    n
}
