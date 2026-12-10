// corpus.md §5.L.4 R-owner-generic-local-after-release ❌ R-Escape: drop glue or a handler's `finally` moves a field typed by a non-`copy` type parameter (`t: T`, `t: Option<T>`) out of `self` before releasing the owner field, then destroys it; or matches `self.t: Option<T>` in place after the release
// Decision 3021 (hole). A value of a non-`copy` type parameter names no region, so a local it was moved into before the owner field's release kept no dependency on `home` (or a handler instance's `_`), and decision 2945's in-place read test covered a bare `T` field only; now, where `self` is decomposed, a type naming such a parameter names the region the owner field binds, at every use (R-Escape clause 7). Shapes: glue binding `t: T` then releasing the arena, glue binding `t: Option<T>`, glue matching `self.t: Option<T>` in place, a `finally` binding `t: T` then releasing the pool, a `finally` binding `t: Option<T>` then handing the pool to a function that destroys it. The base checker accepted every shape. Unchecked, the arena or pool is released with the box live (region-liveness monitor).
//~ ERROR R-Escape @10
//~ ERROR R-Escape @11
//~ ERROR R-Escape @12
//~ ERROR R-Escape @16
//~ ERROR R-Escape @20
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
struct SL<T>: destruct { h: Option<Gen[home] P>, t: T, a: Arena } drop { let t = self.t; let a = self.a; destroy a; destroy t }
struct SO<T>: destruct { h: Option<Gen[home] P>, t: Option<T>, a: Arena } drop { let t = self.t; let a = self.a; destroy a; match t { Some(x) => { destroy x }, None => () } }
struct SM<T>: destruct { h: Option<Gen[home] P>, t: Option<T>, a: Arena } drop { let a = self.a; destroy a; match self.t { Some(x) => { destroy x }, None => () } }
effect Get { tail op get() -> Int; }
handler K<T: destruct>(t: T, nodes: Pool) for Get {
    tail get() { 1 }
    finally { let t = self.t; let p = self.nodes; destroy p; destroy t }
}
handler KO<T: destruct>(t: Option<T>, nodes: Pool) for Get {
    tail get() { 1 }
    finally { let t = self.t; release(self.nodes); match t { Some(x) => { destroy x }, None => () } }
}
fn release(p: Pool) -> Unit { destroy p }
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
fn glue_match[al: Alloc]() -> Int {
    let a = arena[al]();
    let c = with a { new[a.alloc] P { x: 2 } };
    let s = SM<Box[a] P> { h: None<Gen[a] P>, t: Some<Box[a] P>(c), a: a };
    destroy s;
    1
}
fn finally_local[al: Alloc]() -> Int {
    let q = pool[al]();
    let b = with q { new[q.alloc] P { x: 1 } };
    with k = K<Box[q] P>(b, q) { k.get() }
}
fn finally_option[al: Alloc]() -> Int {
    let q = pool[al]();
    let b = with q { new[q.alloc] P { x: 1 } };
    with k = KO<Box[q] P>(Some<Box[q] P>(b), q) { k.get() }
}
fn main[al: Alloc]() -> Int {
    glue_local[al]() +% glue_option[al]() +% glue_match[al]() +% finally_local[al]() +% finally_option[al]()
}
