// corpus.md §5.W.18 A-dyn-owned-holder-beside-borrow ✅ R-Store: `&mut S` handed beside a borrow of a local, `S` holding only an unmarked `dyn` box: the box holds no borrow (R-Dyn clause 3, Rust's `'static` default), so `S` has no borrow position and nothing can be left there (decision 9955)
// R-dyn-marked-holder-beside-borrow with the box unmarked: the agent benchmark's `dyn-reach.weir` (r9200) in Core W.
//~ OUTCOME value 3
struct S: destruct { f: Box[heap] dyn fn(Int) -> Int }
fn put[al: Alloc[heap], fr: Free[heap]](s: &mut S, dep: &Int, k: Int) -> Int {
    let old = replace(&mut s.f, dyn[al] |y: Int| -> Int { y +% k });
    destroy[fr] old;
    *dep
}
fn put1[al: Alloc[heap], fr: Free[heap]](s: &mut S) -> Int {
    let dep = 1;
    put[al, fr](s, &dep, 2)
}
fn main[al: Alloc, fr: Free]() -> Int {
    let s = S { f: dyn[al] |y: Int| -> Int { y } };
    let n = put1[al, fr](&mut s);
    let g = &s.f;
    let v = g(n);
    destroy s;
    v
}
