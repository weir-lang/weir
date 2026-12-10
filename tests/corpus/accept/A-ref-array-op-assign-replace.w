// corpus.md §5.W.25 A-ref-array-op-assign-replace ✅ W-Type: surface `a[i] op= x` on an array a `Ref` or `Rc` reaches is a read `array_get` and a store `array_replace`, which make no `&mut` into the handle's storage (W-Type clause 20), so it writes the array in place (decision 7730)
// The surface program A-ref-array-op-assign-replace elaborated: `x` is bound first, then the index (`next(&mut k)` runs once, so `k` ends at 2), then the element read with `x`, then the store. `(*r)[1] += 10` gives 14, `(*r)[2] *= (*r)[0]` 15, `(*c)[0] -= 7` -6, and a `copy` element copied out, its field written and stored back 1000; with 100 for `k == 2`, value 1123.
//~ OUTCOME value 1123
struct P: forget copy {
    x: Int,
    y: Int,
}

fn next[Panic: Panic](k: &mut usize) -> usize {
    let j = *k;
    *k = add[Panic](j, 1usize);
    j
}

fn main[Alloc: Alloc, Panic: Panic]() -> Int {
    let a = arena[Alloc]();
    let r = alloc_ref(a, [3, 4, 5, 6]);
    let k = 1usize;
    {
        let __bv1 = 10;
        let __bi1: usize = next[Panic](&mut k);
        let __bx1 = add[Panic](array_get[Panic](&*r, __bi1), __bv1);
        let __bo1 = array_replace[Panic](&mut *r, __bi1, __bx1);
    };
    {
        let __bv2 = array_get[Panic](&*r, 0usize);
        let __bi2: usize = 2usize;
        let __bx2 = mul[Panic](array_get[Panic](&*r, __bi2), __bv2);
        let __bo2 = array_replace[Panic](&mut *r, __bi2, __bx2);
    };
    let c = rc[Alloc]([1, 2]);
    {
        let __bv3 = 7;
        let __bi3: usize = 0usize;
        let __bx3 = sub[Panic](array_get[Panic](&*c, __bi3), __bv3);
        let __bo3 = array_replace[Panic](&mut *c, __bi3, __bx3);
    };
    let ps = alloc_ref(a, [P { x: 1, y: 2 }, P { x: 3, y: 4 }]);
    let e = array_get[Panic](&*ps, 1usize);
    e.x = 1000;
    {
        let __bv4 = e;
        let __bo4 = array_replace[Panic](&mut *ps, 1usize, __bv4);
    };
    let once = if k == 2usize { 100 } else { 0 };
    let v = add[Panic](add[Panic](add[Panic](add[Panic](array_get[Panic](&*r, 1usize), array_get[Panic](&*r, 2usize)), array_get[Panic](&*c, 0usize)), {
        let __bp5 = array_ref[Panic](&*ps, 1usize);
        (*__bp5).x
    }), once);
    destroy c;
    v
}
//| struct P: forget copy { x: Int, y: Int }
//| fn next(k: &mut usize) -> usize with Panic {
//|     let j = *k;
//|     *k = j + 1;
//|     j
//| }
//| fn main() -> Int with Alloc, Panic {
//|     let a = arena();
//|     let r = alloc_ref(a, [3, 4, 5, 6]);
//|     let k = 1usize;
//|     (*r)[next(&mut k)] += 10;
//|     (*r)[2] *= (*r)[0];
//|     let c = rc([1, 2]);
//|     (*c)[0] -= 7;
//|     let ps = alloc_ref(a, [P { x: 1, y: 2 }, P { x: 3, y: 4 }]);
//|     let e = (*ps)[1];
//|     e.x = 1000;
//|     (*ps)[1] = e;
//|     let once = if k == 2usize { 100 } else { 0 };
//|     let v = (*r)[1] + (*r)[2] + (*c)[0] + (*ps)[1].x + once;
//|     destroy c;
//|     v
//| }
