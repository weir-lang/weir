// corpus.md §5.L.4 R-tracked-glue-borrow ❌ R-Escape

// Releasing `t` runs `S`'s glue, which reads `g`, destroyed before (object-liveness monitor). `s`'s glue reads `self.r`; releasing `t` runs it after `g` was destroyed.
//~ ERROR R-Escape @13
//~ UNCHECKED violation object-liveness
struct G: destruct { v: Int } drop { event("gdrop") }
struct S: destruct { r: &G } drop { let v = self.r.v; event("sdrop") }
fn main[al: Alloc]() -> Int {
    let g = G { v: 1 };
    let t = tracked_arena[al]();
    let s = alloc_ref(t, S { r: &g });
    destroy g;
    destroy t;
    0
}
//| let s = alloc_ref(t, S { r: &g }); destroy g; destroy t;
