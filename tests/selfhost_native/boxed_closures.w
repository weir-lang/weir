// A box is called through its signature, whichever literal it holds: one made by another's body,
// one that captured another box, one that answers a struct, one for each handler a call supplies.
// Its block goes back to the allocator, with those of the boxes it captured.
effect Say { tail op say(n: Int) -> Unit; }
handler Loud for Say { tail say(n: Int) { event(if n == 1 { "one" } else { "more" }) } }
handler Mute for Say { tail say(n: Int) { () } }
struct Three: forget copy { a: Int, b: Int, c: Int }
fn pick[a: Alloc](up: Bool, z: u8, k: Int) -> Box[_] dyn fn[s: Say, m: Alloc](Int) -> Int {
    if up {
        dyn[a] fn[s: Say, m: Alloc] |x: Int| -> Int {
            // Another literal of the signature, met only when this one is lowered.
            let inner = dyn[m] fn[s: Say, m: Alloc] |y: Int| -> Int { s.say(y); y *% k };
            let r = inner[s, m](x) on_abort { destroy inner };
            destroy inner;
            r +% from<u8, Int>(z)
        }
    } else {
        dyn[a] fn[s: Say, m: Alloc] |x: Int| -> Int { s.say(x); x -% k }
    }
}
fn both[s: Say, a: Alloc](f: &Box[_] dyn fn[s: Say, m: Alloc](Int) -> Int) -> Int { f[s, a](1) +% f[s, a](2) }
fn main[a: Alloc]() -> Int {
    let f = pick[a](true, 7u8, 10);
    let g = pick[a](false, 7u8, 10);
    let x = with s = Loud { both[s, a](&f) +% both[s, a](&g) };
    let y = with s = Mute { both[s, a](&f) };
    let n = 0;
    let count = dyn[a] mut |by: Int| -> Three { n = n +% by; Three { a: n, b: by, c: x } };
    let t = count(3);
    let u = count(4);
    let plus = dyn[a] |v: Int| -> Int { v +% x };
    let twice = dyn[a] |v: Int| -> Int { plus(plus(v)) };
    let z = twice(1);
    destroy twice;
    destroy count;
    destroy f;
    destroy g;
    x *% 1000000 +% y *% 10000 +% z *% 100 +% t.a +% u.a +% u.c +% n
}
