// corpus.md §5.K.18 R-tracked-boxed-glue-borrow ❌ R-Escape

// As R-tracked-glue-borrow with `S` boxed: a `Box` needs drop when its content does, so releasing `t` runs `S`'s glue after `g` was destroyed (object-liveness monitor). (executor mutation pass; kills `needs_drop_in`'s `Ty::Boxed` arm deleted) As R-tracked-glue-borrow with `S` boxed: a `Box` needs drop when its content does, so releasing `t` runs `S`'s glue, which reads `g`, destroyed before (R-Escape).
//~ ERROR R-Escape @13
//~ UNCHECKED violation object-liveness
struct G: destruct { v: Int } drop { event("gdrop") }
struct S: destruct { r: &G } drop { let v = self.r.v; event("sdrop") }
fn main[alloc: Alloc, fr: Free]() -> Int {
    let g = G { v: 1 };
    let t = tracked_arena[alloc]();
    let s = alloc_ref(t, new[alloc] S { r: &g });
    destroy g;
    destroy t;
    0
}
