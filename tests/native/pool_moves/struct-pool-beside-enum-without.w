// A struct holding its home's pool beside an enum of that home in a variant without a pool, moved by a `let`: the region's pool is the struct's field, not the enum's payload.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
enum O: destruct { Has(S[home]), Not }
struct T: destruct { p: Pool[home; N], o: O[home] }
fn main[al: Alloc, pn: Panic]() -> Int {
    let t = T { p: pool[al](), o: Not };
    let g = gen_new(t.p, N { v: 1 });
    let t2 = t;
    for i in 0..100 { let h = gen_new(t2.p, N { v: i }); };
    let x = gen_get[pn](g).v;
    destroy t2;
    x
}
