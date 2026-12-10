// corpus.md §5.K.68 A-region-box-field-store-borrow-kernel ✅ R-Store: a borrow stored into a field of a box in an owner's region lands in local storage
// The kernel model's `store_origins` took a `Box[_]` root but not a `Box[o]` one, reporting R-Store (and W-Type at the `*b`) where weir accepts (decision 3568; `model-frag-diff` seed 14062).
struct R: destruct { f0: Int, f1: &Int }
fn main[rt4: Alloc]() -> Int {
    let x = 6;
    let y = 7;
    let o = arena[rt4]();
    let b = with o { new[o.alloc] R { f1: &x, f0: 1 } };
    (*b).f1 = &y;
    let n = *(*b).f1;
    destroy[o.free] b;
    n
}
