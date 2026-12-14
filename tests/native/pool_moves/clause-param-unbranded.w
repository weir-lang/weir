// A clause's by-value `Pool[N]` parameter named as the performer's pool moved into the handler's state, which the clause grows.
struct N: forget copy { v: Int }
effect U { tail op use2(p: Pool[N]) -> Int; }
handler K(a: Pool[N]) for U {
    tail use2(p: Pool[N]) { destroy p; for i in 0..100 { let h = gen_new(self.a, N { v: i }); }; 0 }
    finally { let m = self.a; destroy m }
}
fn mk[al: Alloc]() -> Pool[N] { pool[al]() }
fn f[al: Alloc, pn: Panic](p: Pool[N]) -> Int {
    let g = gen_new(p, N { v: 5 });
    with u = K(p) { let x = u.use2(mk[al]()); x +% gen_get[pn](g).v }
}
fn main[al: Alloc, pn: Panic]() -> Int { f[al, pn](mk[al]()) }
