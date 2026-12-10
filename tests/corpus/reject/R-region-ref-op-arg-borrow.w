// corpus.md §5.K.14 R-region-ref-op-arg-borrow ❌ R-RegionRef, W-Name

// An op argument `&Ref[home] Leaf` lets the clause read through the `Ref`: `get⟨t⟩` is in the glue's row. (kills `src/check/index.rs:216:13: delete match arm Ty::Boxed(_, t) | Ty::Borrow(_, t) | Ty::Rc(t) in Index<'p>::ref_regions_in`) The op signature's `home` is itself W-Name since decision 243: an effect binds no region; so is the clause parameter's since decision 695: a clause's types name only its handler's binders.
//~ ERROR W-Name @9
//~ ERROR W-Name @10
//~ ERROR R-RegionRef @16
//~ UNCHECKED violation object-liveness
struct Leaf: destruct { name: Str } drop { event("leaf") }
effect Peek { tail op peek(x: &Ref[home] Leaf) -> Unit; }
handler Look for Peek { tail peek(x: &Ref[home] Leaf) { event((*x).name) } }
struct Notify: destruct { target: Ref[home] Leaf } drop[p: Peek] { p.peek(&self.target) }
fn main[al: Alloc]() -> Unit {
    with p = Look {
        let t = tracked_arena[al]();
        let a = alloc_ref(t, Leaf { name: "a" });
        let n = alloc_ref(t, Notify { target: a });
        let b = alloc_ref(t, Leaf { name: "b" });
        n.target = b;
        destroy[p] t
    }
}
//| struct Leaf: destruct { name: Str } drop { event("leaf") }
//| effect Peek { tail op peek(x: &Ref[home] Leaf) -> Unit; }
//| handler Look for Peek { tail peek(x: &Ref[home] Leaf) { event((*x).name) } }
//| struct Notify: destruct { target: Ref[home] Leaf } drop[p: Peek] { p.peek(&self.target) }
//| fn main() -> Unit {
//|     with p = Look {
//|         let t = tracked_arena();
//|         let a = alloc_ref(t, Leaf { name: "a" });
//|         let n = alloc_ref(t, Notify { target: a });
//|         let b = alloc_ref(t, Leaf { name: "b" });
//|         n.target = b;
//|         destroy[p] t
//|     }
//| }
