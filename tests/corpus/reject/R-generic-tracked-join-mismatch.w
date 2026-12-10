// corpus.md §5.V R-generic-tracked-join-mismatch ❌ W-Type
// Struct and enum type arguments are invariant at a join too (decision 238: a parameter may sit in a `Gen[home]` slot that a copy writes), so branches returning `Option<Tracked[A]>` and `Option<Tracked[B]>` are W-Type at the `if`; so are branches with different names (`BoxA<Tracked[A]>` vs `BoxB<Tracked[B]>`) or homes (`Homed<Tracked[A]>[r1]` vs `Homed<Tracked[B]>[r2]`).
//~ ERROR W-Type @13
//~ ERROR W-Type @24
//~ ERROR W-Type @40
struct A: destruct { x: Int } drop { event("a") }
struct B: destruct { x: Int } drop { event("b") }
struct P: forget { x: Int }
struct BoxA<T>: destruct { v: T }
struct BoxB<T>: destruct { v: T }
struct Homed<T>: destruct { r: Ref[home] P, v: T }
fn join_named[alloc: Alloc]() -> Option<Tracked[A]> {
    if coin() {
        let t = tracked_arena[alloc]();
        let r = alloc_ref(t, A { x: 1 });
        Some<Tracked[A]>(t)
    } else {
        let u = tracked_arena[alloc]();
        let r = alloc_ref(u, B { x: 2 });
        Some<Tracked[B]>(u)
    }
}
fn diff_name[alloc: Alloc]() -> Unit {
    let o = if coin() {
        let t = tracked_arena[alloc]();
        let r = alloc_ref(t, A { x: 1 });
        BoxA<Tracked[A]> { v: t }
    } else {
        let u = tracked_arena[alloc]();
        let r = alloc_ref(u, B { x: 2 });
        BoxB<Tracked[B]> { v: u }
    };
    destroy o
}
fn main[alloc: Alloc]() -> Unit {
    let r1 = arena[alloc]();
    let r2 = arena[alloc]();
    let p1 = alloc_ref(r1, P { x: 1 });
    let p2 = alloc_ref(r2, P { x: 2 });
    let h = if coin() {
        let t = tracked_arena[alloc]();
        let ra = alloc_ref(t, A { x: 1 });
        Homed<Tracked[A]> { r: p1, v: t }
    } else {
        let u = tracked_arena[alloc]();
        let rb = alloc_ref(u, B { x: 2 });
        Homed<Tracked[B]> { r: p2, v: u }
    };
    destroy h
}
