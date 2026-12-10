// corpus.md §5.L.17 A-join-named-annotated ✅ W-Type
// Struct and enum arguments join only when equal (decision 238); a constructor's type argument admits a narrower owner, so branches written `Some<Tracked[A, B]>` join (value `()`, trace `a` or `b`).
//~ OUTCOME value ()
struct A: destruct { x: Int } drop { event("a") }
struct B: destruct { x: Int } drop { event("b") }
fn main[al: Alloc]() -> Unit {
    let o = if coin() {
        let t = tracked_arena[al]();
        let r = alloc_ref(t, A { x: 1 });
        Some<Tracked[A, B]>(t)
    } else {
        let u = tracked_arena[al]();
        let r = alloc_ref(u, B { x: 2 });
        Some<Tracked[A, B]>(u)
    };
    match o { Some(t) => destroy t, None => () }
}
