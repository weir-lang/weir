// A `with` whose body never ends and whose use says no type: an `abort`'s value does, a struct larger
// than any the body answers, in a handler that keeps its body running and one that does not, and
// in a clause of another such `with`; a `match` with no arm; and a closure that is a `with`'s value.
struct R: forget { a: Int, s: Str }
effect Y { once op y(n: Int) -> Int; fallible op stop(n: Int) -> Int; raise op die(s: Str) -> !; }
handler H[al: Alloc](k: Int) for Y {
    once y(n: Int) cont c { let r = resume c(n +% self.k); event("y"); r }
    fallible stop(n: Int) { if n > 9 { abort(R { a: n, s: "stop" }) } else { n } }
    raise die(s: Str) { R { a: 1, s: s } }
}
handler Twice[al: Alloc] for Y {
    once y(n: Int) cont c { let r = resume c(n *% 2); event("twice"); r }
    fallible stop(n: Int) { n }
    raise die(s: Str) { loop {} }
}
fn run[al: Alloc](k: Int, d: Bool) -> Int {
    let i = 0;
    let r = with h = H[al](k) {
        loop {
            i = h.y(i);
            i = h.stop(i);
            if d { h.die("die") } else { () }
        }
    };
    event(r.s);
    r.a *% 100 +% i
}
effect In { fallible op i(x: Int) -> Int; }
effect Fx { fallible op fx(x: Int) -> Int; }
handler Inner for In { fallible i(x: Int) { abort(array_repeat(x, 3)) } }
handler Outer for Fx {
    fallible fx(x: Int) {
        let a = with h = Inner { loop { x = h.i(x) } };
        if array_get(&a, 1usize) == 4 { abort(from<u8, Int>(200u8)) } else { x +% 1 }
    }
}
enum V: forget {}
fn none(x: &Option<V>) -> Int { match &*x { Some(v) => match &*v {}, None => 5 } }
fn main[al: Alloc]() -> Int {
    let i = 0;
    let r = with c = Outer { loop { i = c.fx(i) } };
    let g = with h = Twice[al] { i = i +% h.y(2); || -> Int { i +% 1 } };
    let v = None<V>();
    run[al](4, false) +% run[al](1, true) +% r +% none(&v) *% 1000 +% g()
}
