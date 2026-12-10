// corpus.md §5.E R-tracked-mut-region-dep ❌ R-Escape
// `put` stores `h`, in region `r`, into the tracked arena its `&mut` parameter points to; at the call `t` must come to depend on arena `a`, which ends first, and `destroy t` runs `H`'s glue over the released region. The call's write-back hands `t` the owners of the regions its arguments live in (R-Store clause 4, decision 2020). Rewritten over a tracked owner from the budget case R-retire-mut-budget-region-dep.
//~ UNCHECKED violation region-liveness

// --- shared setup ---
struct H: destruct { p: Ref[home] Int } drop { let x = *self.p; event("h") }
// --- case ---
//~ ERROR R-Escape @15
//~ ERROR R-Escape @17
fn put<r: region>(h: H[r], t: &mut Tracked[H[r]]) -> Unit { let q = alloc_ref(t, h); () }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    {
        let a = arena[al]();
        put(H { p: alloc_ref(a, 5) }, &mut t)
    };
    destroy t
}
