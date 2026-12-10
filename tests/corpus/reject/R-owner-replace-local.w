// corpus.md §5.O.3 R-owner-replace-local ❌ R-Escape, W-Type

// R-owner-reassign-through-mut written with `replace(&mut a, arena())`: the old arena, destroyed, was `r`'s region (region-liveness monitor).
//~ ERROR W-Type @11
//~ ERROR R-Escape @13
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, P { x: 1 });
    let o = replace(&mut a, arena[al]());
    destroy o;
    r.x
}
//| struct P: forget { x: Int }
//| fn main() -> Int with Alloc {
//|     let a = arena();
//|     let r = alloc_ref(a, P { x: 1 });
//|     let o = replace(&mut a, arena());
//|     destroy o;
//|     r.x
//| }
