// A body cancelled in every state through three `with`s, whose cleanup suspends to two of them on its
// way out, and goes on unwinding once it is resumed.
effect O { linear op o(n: Int) -> Int; tail op t(n: Int) -> Int; }
effect Y { once op put(v: Int) -> Int; }
struct Tok: linear { v: Int, w: Array[9] Int }
fn eat[o: O](t: Tok) -> Unit {
    let v = t.v +% array_get(&t.w, 8usize);
    discard t;
    event("eat");
    let r = o.o(v);
    if r > 40 { event("big") } else { event("small") }
}
handler Outer[al: Alloc](mut n: Int) for O {
    linear o(n: Int) cont c {
        self.n = self.n +% n;
        event("o");
        let r = resume c(self.n);
        event("p");
        r
    }
    tail t(n: Int) { n }
}
handler Later[o: O](mut q: Queue[Int, once], stop: Int) for Y {
    once put(v: Int) cont k { let z = o.t(v); push(self.q, k); z }
    finally {
        let i = 0;
        loop {
            if i == self.stop { let k = pop(self.q); event("c"); cancel k; break } else {};
            let k = pop(self.q);
            let r = resume k(o.o(i));
            i = i +% 1
        };
        drop_empty(self.q)
    }
}
fn body[y: Y, o: O, al: Alloc](a: Int) -> Int {
    let t = Tok { v: a, w: array_repeat(a, 9usize) };
    let r = with h1 = Outer[al](a) {
        let u = Tok { v: a +% 1, w: array_repeat(2, 9usize) };
        let x = (with h2 = Later[h1](queue(), 1) {
            let q = Tok { v: a +% 2, w: array_repeat(3, 9usize) };
            let m = (h2.put(1) +% h1.o(2) +% o.o(3) +% o.o(4) +% h2.put(5)) on_abort { eat[o](q) };
            eat[h1](q);
            m
        }) on_abort { eat[h1](u); };
        eat[o](u);
        x +% y.put(6)
    } on_abort { eat[o](t) };
    eat[o](t);
    r
}
fn main[al: Alloc]() -> Int {
    let s = 0;
    for i in 0..4 {
        s = s *% 7 +% with j = Outer[al](0) {
            with h = Later[j](queue(), i) {
                let x = body[h, j, al](i +% 1);
                loop { let z = h.put(x); x = x +% z; event("x") }
            }
        }
    };
    s
}
