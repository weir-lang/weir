// corpus.md §5.O.3 A-tracked-glue-helper-no-get ✅ R-RegionRef

// Glue that calls a helper reading no `Ref` adds no `get` atom, so the tracked stores are legal (value (), trace `b, a`).
//~ OUTCOME value ()
//~ TRACE b, a
struct Leaf: destruct { name: Str } drop { say(self.name) }
fn say(s: Str) -> Unit { event(s) }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let a = alloc_ref(t, Leaf { name: "a" });
    let b = alloc_ref(t, Leaf { name: "b" });
    destroy t
}
