// corpus.md §5.V R-generic-copy-mut-alias ❌ R-TypeBound
// `twice` hands two copies of `x: T` to `f`, and R-Spawn clause 15's handing check (`value_writes`) treats a `T: copy` value as no writer. Before decision 254 R-TypeBound admitted `T = &mut Option<Int>`, so `f` received two aliasing `&mut`s and read a `Some` payload after the other had cleared the enum.
//~ ERROR R-TypeBound @9
//~ UNCHECKED violation shape
fn twice<T: copy>(x: T, f: fn(T, T) -> Int) -> Int { f(x, x) }
fn main() -> Int {
    let o = Some<Int>(5);
    let r = &mut o;
    twice<&mut Option<Int>>(r, |p: &mut Option<Int>, q: &mut Option<Int>| -> Int {
        match &mut *p { Some(x) => { *q = None<Int>(); *x }, None => 0 }
    })
}
