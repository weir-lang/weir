// corpus.md §5.D.1 A-store-whole-payload ✅ W-Type clause 18: `*x = e` writes the whole payload of a `Ref`, an `Rc` or a `Box` in place, as assigning its fields one by one does
// Another copy of a handle reads the new value; a payload of `enum` type changes its variant.
//~ OUTCOME value 35271
struct P: forget copy { v: Int }
struct Two: forget { r: &Int, n: Int }
enum E: forget copy { A(Int), B }
fn read(e: E) -> Int { match e { A(n) => n, B => 5 } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, P { v: 0 });
    let s = r;
    *r = P { v: 1 };
    let c = rc[al](P { v: 0 });
    let d = rc_clone(&c);
    *c = P { v: 7 };
    let b = new[al] P { v: 0 };
    *b = P { v: 2 };
    let e = alloc_ref(a, A(4));
    *e = B;
    let n = 3;
    let t = new[al] Two { r: &n, n: 9 };
    *t = Two { r: &n, n: 0 };
    let x = s.v +% d.v *% 10 +% b.v *% 100 +% read(*e) *% 1000 +% *t.r *% 10000;
    destroy[al] t; destroy[al] b; destroy[al] c; destroy[al] d;
    destroy a;
    x
}
