// A `with` whose body never ends and whose use says no type: a clause that suspends says it, by an enum's
// variant, by a local that is a struct, and by a call.
effect Y { once op y(n: Int) -> Int; }
struct P: forget copy { a: Int, b: u8 }
fn made(n: Int) -> Array[2] P { array_repeat(P { a: n, b: 9u8 }, 2usize) }
handler H for Y { once y(n: Int) cont c { if n > 3 { cancel c; None<u8>() } else { resume c(n +% 1) } } }
handler G for Y {
    once y(n: Int) cont c { if n > 3 { cancel c; let t = P { a: n, b: 7u8 }; t } else { resume c(n +% 1) } }
}
handler F for Y { once y(n: Int) cont c { if n > 6 { cancel c; made(n) } else { resume c(n +% 1) } } }
fn main() -> Int {
    let i = 0;
    let r = with h = H { loop { i = h.y(i) } };
    let s = with g = G { loop { i = g.y(i) } };
    let t = with f = F { loop { i = f.y(i) } };
    match r { Some(_) => 1, None => 2 } +% s.a *% 10 +% from<u8, Int>(s.b) *% 100 +% array_get(&t, 1usize).a *% 1000
}
