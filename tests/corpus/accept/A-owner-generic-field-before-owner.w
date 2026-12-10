// corpus.md §5.L.4 A-owner-generic-field-before-owner ✅ R-owner-generic-field-after-owner's neighbour: `t: T` declared before the owner field, and a handler `finally` destroying `self.t` before releasing the owner
// Decision 2945. `t`, possibly in `home`, is destroyed while its owner still holds the region, in field order and in the `finally` body (value 0 +% 1).
//~ OUTCOME value 1
struct P: forget { x: Int }
struct S<T>: destruct { b: Box[home] P, t: T, a: Arena }
effect Get { tail op get() -> Int; }
handler K<T: destruct>(t: T, nodes: Pool) for Get {
    tail get() { 1 }
    finally { let t = self.t; destroy t; let p = self.nodes; destroy p }
}
fn field_order[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = with a { new[a.alloc] P { x: 1 } };
    let c = with a { new[a.alloc] P { x: 2 } };
    let s = S<Box[a] P> { b: b, t: c, a: a };
    destroy s;
    0
}
fn finally_order[al: Alloc]() -> Int {
    let q = pool[al]();
    let b = with q { new[q.alloc] P { x: 1 } };
    with k = K<Box[q] P>(b, q) { k.get() }
}
fn main[al: Alloc]() -> Int { field_order[al]() +% finally_order[al]() }
