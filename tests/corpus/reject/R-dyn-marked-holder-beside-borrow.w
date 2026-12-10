// corpus.md §5.W.18 R-dyn-marked-holder-beside-borrow ❌ R-Store: A-dyn-owned-holder-beside-borrow with the box marked `&`: it may hold `&` copies, so `S.f` is a borrow position and `put` may leave a borrow of `dep` there (R-Store clause 1; decision 9955)
// No store happens, so no monitor fires: the case pins what the marked type admits.
//~ ERROR R-Store @12
struct S: destruct { f: Box[heap] dyn & fn(Int) -> Int }
fn put[al: Alloc[heap], fr: Free[heap]](s: &mut S, dep: &Int, k: Int) -> Int {
    let old = replace(&mut s.f, dyn[al] & |y: Int| -> Int { y +% k });
    destroy[fr] old;
    *dep
}
fn put1[al: Alloc[heap], fr: Free[heap]](s: &mut S) -> Int {
    let dep = 1;
    put[al, fr](s, &dep, 2)
}
fn main[al: Alloc, fr: Free]() -> Int {
    let s = S { f: dyn[al] & |y: Int| -> Int { y } };
    let n = put1[al, fr](&mut s);
    let g = &s.f;
    let v = g(n);
    destroy s;
    v
}
