// corpus.md §5.S.5 R-owned-cell-ref-box-replace ❌ W-Type: `replace` of a `Box` field of a tracked-arena object through a copy of its `Ref` while `s` borrows into the box (decision 7751)
// The `Ref` holder of R-owned-cell-rc-box-replace: every copy of `x` reaches the object, so the field's box is freed under `s`. Unchecked, object-liveness reports the read.
//~ ERROR W-Type @13
//~ UNCHECKED violation object-liveness
struct N: forget { k: Int }
struct P: forget { bx: Box[home] N, w: Int }
fn main[al: Alloc]() -> Int {
    let a = tracked_arena[al]();
    let v = with a {
        let x = alloc_ref(a, P { bx: new[a.alloc] N { k: 1 }, w: 0 });
        let y = x;
        let s = &(*x.bx).k;
        let old = replace(&mut y.bx, new[a.alloc] N { k: 2 });
        destroy old;
        *s
    };
    destroy a;
    v
}
