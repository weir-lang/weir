// corpus.md §5.V R-generic-arena-forget-box ❌ R-RegionRef
// `T: forget` admits `Box[a] P` because `Box[a] P` is `forget` by `destr`, yet `must_destroy(T)` is still true for an abstract `T: forget`, so `alloc_ref(a, x: T)` in a generic helper is rejected (R-RegionRef; region-liveness monitor when `a` is released holding `Box[a] P`).
//~ ERROR R-RegionRef @9
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn put_forget<T: forget>[al: Alloc](f: fn(&Arena) -> T) -> Unit {
    let a = arena[al]();
    let x = f(&a);
    let r = alloc_ref(a, x);
    ()
}
fn main[al: Alloc]() -> Unit {
    let a = arena[al]();
    put_forget<Box[a] P>[al](|u: &Arena| -> Box[a] P {
        with a { new[a.alloc] P { x: 1 } }
    })
}
