// corpus.md §5.K.34 R-gen-field-reborrow ❌ W-Type, R-Escape (R-GenCheck clause 6): a borrow through a node's `Box` lies in the node, an `&mut` a node holds lends none, and what `&*(*[pa] g).r` borrows ends with what the pool holds
//~ ERROR W-Type @8
//~ ERROR W-Type @11
//~ ERROR R-Escape @15
struct N: forget copy { r: &Int }
struct X: forget { m: &mut Int }
struct B: destruct { b: Box[home] Int }
fn boxed[pn: Panic](g: Gen[_] B) -> Int { let r = &*(*[pn] g).b; *r }
fn unique[pn: Panic](g: Gen[_] X) -> Unit {
    // The write itself is refused too, for the shared path (W-Type clause 15).
    let m = &mut *(*[pn] g).m; *m = 1
}
fn ends[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let r = { let n = 7; let g = gen_new(p, N { r: &n }); &*(*[pn] g).r };
    let v = *r;
    destroy p;
    v
}
fn main() -> Int { 0 }
