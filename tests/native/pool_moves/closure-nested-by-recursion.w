// Closures nested by recursion deeper than each has an instance of its own, over a pool of its caller.
fn go[pn: Panic](n: Int, f: fn(Int) -> Int) -> Int { if n == 0 { f(0) } else { go[pn](n -% 1, |x: Int| -> Int { f(x) +% 1 }) } }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, 7);
    let r = go[pn](200, |x: Int| -> Int { if gen_live(p, g) { x +% *[pn] g } else { x } });
    destroy p;
    r
}
