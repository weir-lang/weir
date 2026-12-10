// corpus.md §5.O.5 R-migrate-tracked-owner-held ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// R-migrate-tracked-release-glue's cause without migrating glue: `t` is live across the `WorkStealing` suspension and released after it, so `W`'s glue drops the `Rc` its field holds on the thread the task moved to (migration monitor). A tracked or pool owner is as portable as the types its release list names (R-RegionRef clause 6).
//~ ERROR R-Migrate @11
//~ UNCHECKED violation migration
struct B: forget { x: Int }
struct W: destruct { b: Rc[home] B } drop { event("w") }
fn main[al: Alloc]() -> Unit { with mv = WorkStealing {
    let t = tracked_arena[al]();
    alloc_ref(t, W { b: with t { rc[t.alloc](B { x: 1 }) } });
    shield { mv.readable() };
    destroy t
} }
//| struct B: forget { x: Int }
//| struct W { b: Rc<B> in home } drop { event("w") }
//| fn main() with Alloc {
//|     let t = tracked_arena();
//|     alloc_ref(t, W { b: with t { rc(B { x: 1 }) } });
//|     shield { mv.readable() };
//|     destroy t
//| }
