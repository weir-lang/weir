// An `abort` out of a loop inside a `with` inside a `with`, and a `break`, a `continue` and a
// `return` out of both: every `finally` between runs once, guards only for the abort.
effect Get { fallible op get(k: Int) -> Int; }
effect Tick { tail op tick() -> Int; }

handler Until(n: Int) for Get {
    fallible get(k: Int) { if k < self.n { k *% 2 } else { abort(0 -% k) } }
    finally { event("until") }
}

handler Count(mut n: Int) for Tick {
    tail tick() { self.n = self.n +% 1; self.n }
    finally { event("count") }
}

fn sum[g: Get, t: Tick]() -> Int {
    let s = 0;
    for i in 0..10 {
        s = s +% g.get(i) on_abort { event("in the loop") };
        t.tick();
    };
    s
}

fn abort_out(n: Int) -> Int {
    with g = Until(n) {
        let r = with t = Count(0) { sum[g, t]() };
        r +% 1
    }
}

fn leave(n: Int) -> Int {
    let s = 0;
    for i in 0..5 {
        let v = with g = Until(100) {
            with t = Count(i) {
                if i == 1 { continue } else { () };
                if i == n { break } else { () };
                if n < i { return 0 -% i } else { () };
                { g.get(t.tick()) } on_abort { event("never") }
            }
        };
        s = s +% v
    };
    s
}

fn main() -> Int {
    abort_out(4) +% abort_out(100) *% 1000 +% leave(3) *% 1000000 +% leave(0 -% 1)
}
