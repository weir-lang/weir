// Tasks whose frames are larger than a chunk and hold values of a page's alignment, in a capture, an
// ask and what it is resumed with, from an allocator of the program's (R-FrameAlloc clause 15); each
// task makes the next, and one is cancelled before it starts.
struct P: forget copy align(4096) { a: Int, b: u8 }
struct W: forget copy { x: Array[1500] Int }
struct T: linear { p: P }
fn eat(t: T) -> Int { let v = t.p.a; discard t; v }
effect Sp { tail op spawn(f: held fn() -> Unit) -> Unit; once op pause(p: P, w: W) -> P; }
handler Count[up: Alloc](n: &Atomic[Int]) for Alloc shared region up {
    tail alloc(l: Layout) { let o = fetch_add(self.n, 1, SeqCst); up.alloc(l) }
    tail free(p: Mem[_]) { let o = fetch_add(self.n, 1000, SeqCst); up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
handler Run(s: Slots[Unit, once]) for Sp shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    once pause(p: P, w: W) cont k {
        event("p");
        resume k(P { a: p.a +% array_get(&w.x, 1499usize), b: p.b })
    }
    finally {
        let i = 0;
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                if i == 2 { cancel k } else { resume k(()) };
                slot_done(self.s);
                i = i +% 1
            } else { break }
        };
        slot_drop(self.s)
    }
}
fn walk[s: Sp](sum: &Atomic[Int], n: Int) -> Unit {
    if n == 0 { return () } else {};
    let p = P { a: n *% 100, b: 4u8 };
    let t = T { p: p };
    let w = W { x: array_repeat(n, 1500usize) };
    s.spawn(move(t on_abort { let x = eat(t); event("t") }) || -> Unit {
        let q = s.pause(p, w) on_abort { let x = eat(t); event("u") };
        let z = s.pause(q, w) on_abort { let x = eat(t); event("v") };
        let g = fetch_add(sum, z.a +% eat(t) +% from<u8, Int>(q.b), SeqCst);
        walk[s](sum, n -% 1);
        event("ran")
    })
}
fn main[al: Alloc]() -> Int {
    let sum = atomic(0);
    let n = atomic(0);
    with c = Count[al](&n) { with s = Run(slots[c]()) { walk[s](&sum, 4) } };
    event("e");
    atomic_load(&sum, SeqCst) *% 100000 +% atomic_load(&n, SeqCst)
}
