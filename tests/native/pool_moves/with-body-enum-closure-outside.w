// A `with` body moving into a struct an enum holding its home's pool, which a closure made outside the body reads: the body stores the pool's new address in the closure's environment too (decision 14515, refused by `weir build` before).
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
enum O: destruct { Has(S[home]), Not }
struct T: destruct { o: O[home] }
fn growo(o: &mut O[_]) -> Unit { match &mut *o { Has(t) => { for i in 0..100 { let h = gen_new(t.q, N { v: i }); } }, Not => () } }
effect Nop { tail op nop() -> Int; }
handler Z() for Nop { tail nop() { 0 } }
fn main[al: Alloc, pn: Panic]() -> Int {
    let o = Has(S { q: pool[al]() });
    let g = match &mut o { Has(t) => gen_new(t.q, N { v: 1 }), Not => loop { () } };
    let f = || -> Int { gen_get[pn](g).v };
    with z = Z() { let w = T { o: o }; growo(&mut w.o); let x = f(); destroy w; x }
}
