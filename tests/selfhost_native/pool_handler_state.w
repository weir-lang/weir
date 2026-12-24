// A pool moved into a handler's state, whose clauses and body both hold its handles, and one of the
// body's own that a handle is followed into after a clause that suspends.
struct N: forget copy { v: Int }
effect Rd { tail op rd(k: Int) -> Int; once op wait(k: Int) -> Int; }
handler K[pn: Panic](g: Gen[_] N, p: Pool, mut n: Int) for Rd {
    tail rd(k: Int) {
        let h = gen_new(self.p, N { v: k });
        self.n = self.n +% 1;
        (*[pn] self.g).v +% gen_get[pn](h).v
    }
    once wait(k: Int) cont c {
        let h = gen_new(self.p, N { v: k });
        let v = gen_get[pn](h).v;
        resume c(v +% self.n)
    }
    finally {
        let q = self.p;
        let h = gen_new(q, N { v: 8 });
        if gen_get[pn](h).v +% (*[pn] self.g).v == 13 { event("end") } else { event("other") };
        destroy q
    }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 5 });
    with r = K[pn](g, p, 0) {
        let a = r.rd(10);
        let b = r.wait(100);
        for i in 0..20 { let z = r.rd(i); () };
        let o = pool[al]();
        let h = gen_new(o, N { v: 1000 });
        let c = r.wait(200) on_abort { destroy o };
        let d = gen_get[pn](h).v;
        destroy o;
        a +% b +% c +% d
    }
}
