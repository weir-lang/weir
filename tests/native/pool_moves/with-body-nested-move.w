// Two `with` bodies deep, the inner moving a pool into a struct that a closure made outside both reads.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
effect Nop { tail op nop() -> Int; }
handler Z() for Nop { tail nop() { 0 } }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 8 });
    let f = || -> Int { gen_get[pn](g).v };
    with z = Z() {
        let y = f();
        with w = Z() {
            let s = S { q: p };
            for i in 0..100 { let h = gen_new(s.q, N { v: i }); };
            let k = || -> Int { f() +% y };
            let x = k();
            let t = s; destroy t;
            x
        }
    }
}
