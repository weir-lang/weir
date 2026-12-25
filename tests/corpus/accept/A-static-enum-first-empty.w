// corpus.md §5.V A-static-enum-first-empty ✅ W-Static: an enum whose first variant is empty starts as that variant, so "not made yet" is a value of the type, and what it owns once made rests there undestroyed (clauses 1, 2)
// `made` puts a box in `held` at its first call. No code drops a `static`, so the box is no leak a monitor reports.
//~ OUTCOME value 7
enum Held: destruct { Nothing, Device(Box[heap] Int) }
static held: Held;
fn made[a: Alloc[heap]]() -> Unit {
    let first = { let h = unsafe { ptr_ref(held()) }; match &*h { Nothing => true, Device(_) => false } };
    if first { let b = new[a] (7); unsafe { ptr_write(held(), Device(b)) } } else { () }
}
fn main[a: Alloc[heap]]() -> Int {
    made[a]();
    made[a]();
    let h = unsafe { ptr_ref(held()) };
    match &*h { Nothing => 0, Device(b) => **b }
}
