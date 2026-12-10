// corpus.md §5.V A-generic-writer-uncopied ✅ R-TypeBound
// Neighbour of R-generic-copy-mut-alias and R-generic-copy-region-spawn: a parameter without `copy` admits an `&mut` and a region handle, which the body may only move once, and a `copy` struct field admits a shared borrow (decision 254).
//~ OUTCOME value 13
struct Node: forget copy { v: Int }
struct Two<T: copy>: forget copy { a: T, b: T }
fn apply<T>(x: T, f: fn(T) -> Int) -> Int { f(x) }
fn main[al: Alloc]() -> Int {
    let o = Some<Int>(5);
    let n = apply<&mut Option<Int>>(&mut o, |p: &mut Option<Int>| -> Int {
        match &mut *p { Some(x) => { *x = *x +% 1; *x }, None => 0 }
    });
    let t = Two<&Option<Int>> { a: &o, b: &o };
    let m = match *t.a { Some(x) => x, None => 0 };
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    let k = apply<Ref[a] Node>(r, |p: Ref[a] Node| -> Int { p.v = p.v +% 0; p.v });
    n +% m +% k
}
