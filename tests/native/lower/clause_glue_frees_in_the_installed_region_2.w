// A handler instance's type arguments were erased, so in its clauses and `finally` `T =
// P<Box[heap] V>` read `P<Box[_] V>`: `destroy` of it handed `_` to `P`'s glue, which binds no
// `_`, and the glue skipped the box's `free` (one root-heap block left) where the interpreter
// frees it through the clause's `fr`.
// Replaces tests/native.rs `clause_glue_frees_in_the_installed_region`.
struct V: forget { x: Int }
struct P<U>: destruct { u: U }
effect Consume<S> { tail op consume(x: S) -> Unit row { Free }; }
effect Get { tail op get() -> Int; }
handler H<T: drops {fr}>[fr: Free](w: T) for Get destruct {
    tail get() { 1 }
    finally { let w: T = self.w; destroy w }
}
fn main[al: Alloc, fr: Free]() -> Int {
    with h = H<P<Box[heap] V>>[fr](P<Box[heap] V> { u: new[al] V { x: 5 } }) { h.get() }
}

//> outcome: value 1
//> trace:
