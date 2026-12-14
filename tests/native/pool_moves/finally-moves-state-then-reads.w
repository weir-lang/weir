// `finally` moves a pool out of the handler's state, then reads a handle of it after growing it.
struct N: forget copy { v: Int }
effect Rd { tail op rd() -> Int; }
handler K[pn: Panic](a: Pool[N], ga: Gen[_] N) for Rd {
    tail rd() { for i in 0..100 { let h = gen_new(self.a, N { v: i }); }; gen_get[pn](self.ga).v }
    finally { let m = self.a; let x = gen_get[pn](self.ga).v; for i in 0..100 { let h = gen_new(m, N { v: i }); }; let y = gen_get[pn](self.ga).v; destroy m }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let ga = gen_new(p, N { v: 1 });
    with k = K[pn](p, ga) { k.rd() }
}
