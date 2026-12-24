// A value computed before a `with` and read after its body jumped out of it, in a function that may
// suspend inside that body but did not on the way out: it is kept in the frame. By a `break`, and by
// `break`s and `return`s through two and three `with`s.
effect Y { once op y(n: Int) -> Int; }
handler H[al: Alloc](k: Int) for Y {
    once y(n: Int) cont c { event("y"); let r = resume c(n *% self.k); event("r"); r }
}
effect Z { once op z(n: Int) -> Int; }
handler J[al: Alloc](k: Int) for Z {
    once z(n: Int) cont c { event("z"); let r = resume c(n +% self.k); event("s"); r }
}
fn w(a: Int) -> Int { event("w"); a *% 7 }
fn f[z: Z, al: Alloc](a: Int) -> Int {
    w(a) +% loop {
        let r = with h = H[al](2) {
            if a > 5 { break 1 } else { () };
            let q = z.z(a);
            h.y(q)
        };
        a = a +% r
    }
}
fn three[z: Z, al: Alloc](a: Int) -> Int {
    w(a) +% with h1 = H[al](2) {
        w(a +% 1) *% with h2 = J[al](3) {
            w(a +% 2) -% with h3 = H[al](5) {
                if a == 0 { return 77 } else { () };
                let x = h3.y(h2.z(h1.y(z.z(a))));
                if a == 1 { return x } else { () };
                x +% h1.y(1)
            }
        }
    }
}
fn brk[z: Z, al: Alloc](a: Int) -> Int {
    let n = 0;
    w(a) +% loop {
        let out = with h1 = H[al](2) {
            n = n +% h1.y(1);
            if n > 30 { break n } else { () };
            w(n) +% loop {
                with h2 = J[al](3) {
                    if n > 6 { n = n +% 3; break n } else { () };
                    n = n +% h2.z(h1.y(z.z(1)));
                    continue
                }
            }
        };
        n = n +% 5 +% out
    }
}
fn main[al: Alloc]() -> Int {
    with j = J[al](1) {
        let s = 0;
        for i in 0..4 { s = s *% 3 +% three[j, al](i) };
        s +% f[j, al](1) +% f[j, al](9) +% brk[j, al](2)
    }
}
