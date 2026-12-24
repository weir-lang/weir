// corpus.md §5.O.3 R-owner-replace-arena-field ❌ R-Escape, W-Type

// R-owner-replace-field with an arena: `s.r: Ref[home] P` outlives the arena `replace` swaps out of `s.a` (region-liveness monitor). `destroy s` is not reported: only the refused `replace` parts `s` from the owner of its home (decision 15985).
//~ ERROR W-Type @14
//~ ERROR R-Escape @16
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
struct S: destruct { a: Arena, r: Option<Ref[home] P> }
fn main[al: Alloc]() -> Int {
    let b = arena[al]();
    let s = S { a: b, r: None<Ref[b] P> };
    let p = alloc_ref(s.a, P { x: 1 });
    s.r = Some<Ref[b] P>(p);
    let old = replace(&mut s.a, arena[al]());
    destroy old;
    let v = match s.r { Some(q) => q.x, None => 0 };
    destroy s;
    v
}
