// corpus.md §5.K.62 A-guard-cancel-backing-in-guard ✅ R-Owner: the guard of `io.readable()` allocates through tracked arena `t`; where `WorkStealing` cancels the task, the guard runs and `t`'s backing runs for `main` at the allocation
// The check enters `t`'s backing where the guard's `alloc_ref` runs (decision 722). A prelude executor resumes or cancels a body with no clause frame of its own, so the walk passed the `with`'s body and then its `with` straight from the cancel's frame: it read `main`'s point as the perform, an unconformed run, found by the mutation fuzzer in decision 724's gate (WEIR_MUT_SEED=13). Leaving a `with` whose body the walk passed now takes up that body's point (decision 726). Paths: value `()`, and the cancel's halt.
//~ OUTCOME value ()
struct X: destruct { x: Int } drop { event("x") }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    with io = WorkStealing {
        io.readable() on_abort {
            alloc_ref(t, X { x: 1 });
        }
    };
    destroy t
}
