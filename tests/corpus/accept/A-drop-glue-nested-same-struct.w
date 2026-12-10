// corpus.md §5.O.6 A-drop-glue-nested-same-struct ✅ R-DropRow

// R-drop-glue-nested-same-struct in `main[fr: Free]`: the nested
// `A`'s glue takes the root's `Free` lexically. Value ().
//~ OUTCOME value ()
struct A: destruct { t: Tracked[A] } drop[f: Free] { () }
fn main[al: Alloc]() -> Unit {
    let s = arena[al]();
    let t: Tracked[A] = tracked_arena[al]();
    let inner: Tracked[A] = tracked_arena[al]();
    let x = alloc_ref(t, A { t: inner });
    let a = A { t: t };
    destroy[s.free] a
}
