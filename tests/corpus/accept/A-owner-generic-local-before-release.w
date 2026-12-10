// corpus.md §5.L.4 A-owner-generic-local-before-release ✅ R-Escape: R-owner-generic-local-after-release with each `T` value destroyed before the owner field's release, though moved out of `self` first, and the owner moved to a local before that
// Decision 3021. The region the owner field binds is found by its identity, so the local the owner moved into binds it: a `T` value destroyed while that local still owns it uses a live region.
//~ OUTCOME value 3
struct P: forget { x: Int }
struct SL<T>: destruct { h: Option<Gen[home] P>, t: T, a: Arena } drop { let t = self.t; let a = self.a; destroy t; destroy a }
struct SO<T>: destruct { h: Option<Gen[home] P>, t: Option<T>, a: Arena } drop { let a = self.a; let t = self.t; match t { Some(x) => { destroy x }, None => () }; destroy a }
effect Get { tail op get() -> Int; }
handler K<T: destruct>(t: T, nodes: Pool) for Get {
    tail get() { 1 }
    finally { let p = self.nodes; let t = self.t; destroy t; destroy p }
}
fn glue_local[al: Alloc]() -> Int {
    let a = arena[al]();
    let c = with a { new[a.alloc] P { x: 2 } };
    let s = SL<Box[a] P> { h: None<Gen[a] P>, t: c, a: a };
    destroy s;
    1
}
fn glue_option[al: Alloc]() -> Int {
    let a = arena[al]();
    let c = with a { new[a.alloc] P { x: 2 } };
    let s = SO<Box[a] P> { h: None<Gen[a] P>, t: Some<Box[a] P>(c), a: a };
    destroy s;
    1
}
fn finally_local[al: Alloc]() -> Int {
    let q = pool[al]();
    let b = with q { new[q.alloc] P { x: 1 } };
    with k = K<Box[q] P>(b, q) { k.get() }
}
fn main[al: Alloc]() -> Int {
    glue_local[al]() +% glue_option[al]() +% finally_local[al]()
}
