// corpus.md §5.K.14 R-region-ref-op-arg-wrapper ❌ R-RegionRef, W-Name

// An op argument of a homed struct holding a `Ref[home] Leaf` lets the clause read through it: `get⟨t⟩` is in the glue's row. (kills `src/check/index.rs:217:13: delete match arm Ty::Named(n, home) in Index<'p>::ref_regions_in`) The op signature's `home` is itself W-Name since decision 243: an effect binds no region; so is the clause parameter's since decision 695: a clause's types name only its handler's binders.
//~ ERROR W-Name @10
//~ ERROR W-Name @11
//~ ERROR R-RegionRef @17
//~ UNCHECKED violation object-liveness
struct Leaf: destruct { name: Str } drop { event("leaf") }
struct Wrap: forget copy { r: Ref[home] Leaf }
effect Peek { tail op peek(x: Wrap[home]) -> Unit; }
handler Look for Peek { tail peek(x: Wrap[home]) { event(x.r.name) } }
struct Notify: destruct { target: Wrap } drop[p: Peek] { p.peek(self.target) }
fn main[al: Alloc]() -> Unit {
    with p = Look {
        let t = tracked_arena[al]();
        let a = alloc_ref(t, Leaf { name: "a" });
        let n = alloc_ref(t, Notify { target: Wrap { r: a } });
        let b = alloc_ref(t, Leaf { name: "b" });
        n.target = Wrap { r: b };
        destroy[p] t
    }
}
//| struct Leaf: destruct { name: Str } drop { event("leaf") }
//| struct Wrap: forget copy { r: Ref[home] Leaf }
//| effect Peek { tail op peek(x: Wrap[home]) -> Unit; }
//| handler Look for Peek { tail peek(x: Wrap[home]) { event(x.r.name) } }
//| struct Notify: destruct { target: Wrap } drop[p: Peek] { p.peek(self.target) }
//| fn main() -> Unit {
//|     with p = Look {
//|         let t = tracked_arena();
//|         let a = alloc_ref(t, Leaf { name: "a" });
//|         let n = alloc_ref(t, Notify { target: Wrap { r: a } });
//|         let b = alloc_ref(t, Leaf { name: "b" });
//|         n.target = Wrap { r: b };
//|         destroy[p] t
//|     }
//| }
