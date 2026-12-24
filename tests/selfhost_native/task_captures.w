// What a task owns: the value of a loop's variable where it was handed over, a struct moved in and
// a wide `copy` one; and a task cancelled before it starts, whose guards run in its place, in order.
struct Tok: linear { v: Int }
struct Wide: forget copy { a: Int, b: Int, c: Int, d: Int }
fn eat(t: Tok) -> Int { let v = t.v; discard t; v }
effect Sp { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Run(s: Slots[Unit, once], n: Int) for Sp shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        let i = 0;
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                if i < self.n { resume k(()) } else { cancel k };
                slot_done(self.s);
                i = i +% 1
            } else { break }
        };
        slot_drop(self.s)
    }
}
fn work[s: Sp](sum: &Atomic[Int], n: Int) -> Unit {
    let i = 0;
    loop {
        if i == n { break } else {};
        i = i +% 1;
        let w = Wide { a: i, b: 10 *% i, c: 100, d: 1000 };
        let t = Tok { v: i };
        let u = Tok { v: 7 };
        s.spawn(move(t on_abort { event("t"); let x = eat(t); () }, u on_abort { event("u"); let x = eat(u); () }) || -> Unit {
            let got = fetch_add(sum, w.a +% w.b +% w.c +% w.d +% i +% eat(t) +% eat(u), SeqCst);
            event("ran")
        })
    }
}
fn main[al: Alloc]() -> Int {
    let sum = atomic(0);
    with s = Run(slots[al](), 2) { work[s](&sum, 4) };
    atomic_load(&sum, SeqCst)
}
