// corpus.md §5.V A-tparam-named-like-variant ✅ W-Name A type parameter or a `comptime for` binder spelled like a variant leaves the variant a value: an expression reads the value namespace, which neither enters (decision 3854)
// `load<SeqCst>` passes the prelude's `Ordering::SeqCst`, `pick<Red>` matches the program's `Red`, and `count`'s variant binder `Green` reads the variant `Green` in its body. The checker and native lowering always read a bare name in an expression as a local, then a variant; the interpreter's lookup also returned type parameters and `comptime for` binders, so each of these runs ended `ill-formed: … is not a value in scope` (decision 3854, found by the mutation fuzzer on std's `lockfree` after decision 3793 lifted W-Name's ban on type parameters spelled like items).
//~ OUTCOME value 14
enum Color: forget copy { Red, Green }
fn load<SeqCst: copy>(x: SeqCst) -> Int {
    let a = atomic(10);
    atomic_load(&a, (SeqCst))
}
fn pick<Red: copy>(x: Red) -> Int {
    match (Red) { Red => 2, Green => 0 }
}
fn count() -> Int {
    let t = atomic(0);
    comptime for Green in variants<Color>() {
        let _ = fetch_add(&t, match (Green) { Red => 0, Green => 1 }, (SeqCst));
    };
    atomic_load(&t, (SeqCst))
}
fn main() -> Int { load<Int>(1) +% pick<Bool>(true) +% count() }
