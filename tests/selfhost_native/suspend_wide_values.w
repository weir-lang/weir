// A suspended op's operands and answer wider than a register, and a `with`'s value that is one.
struct W: forget copy { a: Int, b: Int, c: Int, d: Int }
effect S { linear op swap(w: W, s: Str, v: u8) -> W; }
handler Rev[al: Alloc](mut n: Int) for S {
    linear swap(w: W, s: Str, v: u8) cont k {
        event(s);
        self.n = self.n +% w.a;
        let r = resume k(W { a: w.d, b: w.c, c: w.b, d: self.n });
        W { a: r.a +% 1, b: r.b, c: r.c, d: r.d }
    }
}
fn go[s: S](w: W) -> W { let x = s.swap(w, "one", 1u8); s.swap(x, "two", 2u8) }
fn main[al: Alloc]() -> Int {
    let r = with s = Rev[al](0) { go[s](W { a: 1, b: 20, c: 300, d: 4000 }) };
    r.a +% r.b +% r.c +% r.d
}
