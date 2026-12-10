// corpus.md §5.L.9 A-tracked-homed-row ✅ A homed value stored in a tracked arena lives in its home

// an owner's release list writes its own region `home`, and a bare homed struct there is homed in it.
//~ OUTCOME value ()
//~ TRACE s
struct S: destruct { r: Ref[home] Int } drop { event("s") }
fn rel(t: Tracked[S]) -> Unit { destroy t }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let a = alloc_ref(t, 1);
    let x = alloc_ref(t, S { r: a });
    rel(t)
}
//| fn main() -> Unit {
//|     let t = tracked_arena();
//|     let a = alloc_ref(t, 1);
//|     let x = alloc_ref(t, S { r: a });
//|     rel(t)
//| }
