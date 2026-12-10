// corpus.md §5.K.68 A-region-box-deref-field-kernel ✅ W-Type: `(*b).f0` where `b` is a box in an owner's region reads its field
// The kernel model typed `*b` only for a `Box[_]`, `&` or `&mut`, so a `Box[o]` in an owner's region gave W-Type; weir dereferences it as any box (S6 R5, decision 3565; `model-frag-diff` seed 1371).
struct R: destruct { f0: Int }
fn main[rt4: Alloc, rt5: Free]() -> Int {
    let o = arena[rt4]();
    let b = with o { new[o.alloc] R { f0: 3 } };
    let v = new[rt4] R { f0: (*b).f0 };
    let n = (*v).f0;
    destroy[o.free] b;
    destroy v;
    n
}
