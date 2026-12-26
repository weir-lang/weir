// A handler instance's type arguments were erased, so in its clauses and `finally` `T =
// P<Box[heap] V>` read `P<Box[_] V>`: `destroy` of it handed `_` to `P`'s glue, which binds no
// `_`, and the glue skipped the box's `free` (one root-heap block left) where the interpreter
// frees it through the clause's `fr`.
// Replaces tests/native.rs `clause_glue_frees_in_the_installed_region`.
struct V: forget { x: Int }
struct P<U>: destruct { u: U }
effect Consume<S> { tail op consume(x: S) -> Unit row { Free }; }
handler DropIt<T: drops {fr}>[a: Alloc, fr: Free[heap]] for Consume<T> {
    tail consume(x: T) { destroy x }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let p = P<Box[heap] V> { u: new[al] V { x: 5 } };
    let r = arena[al]();
    with r { with h = DropIt<P<Box[heap] V>>[r.alloc, fr] { h.consume(p) } };
    destroy r;
    1
}

//> outcome: value 1
//> trace:
