// corpus.md §5.K.21 A-home-glue-annotation ✅ A homed struct's drop glue writes `Ref[home] Leaf` in a `let` annotation: `home` is bound there, where `self` lives in it (decision 243)
//~ OUTCOME value 0
//~ TRACE one
struct Leaf: forget { v: Int }
struct N: destruct { t: Ref[home] Leaf } drop { let r: Ref[home] Leaf = self.t; if r.v == 1 { event("one") } else { event("other") } }
fn main[al: Alloc]() -> Int {
    let t = arena[al]();
    let a = alloc_ref(t, Leaf { v: 1 });
    let n = N { t: a };
    destroy n;
    destroy t;
    0
}
