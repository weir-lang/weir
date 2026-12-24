// corpus.md §5.D.1 A-shield-around-resume ✅ `shield` clause 3: a clause that resumes its body inside `shield` shields what the body then suspends on past the clause's handler, so cancelling that halts; a `with` inside the body is not past it
// `z`'s handler cancels its own body, which no `shield` encloses; `x`'s holds a continuation with `HB`'s clause in it, inside its `shield`.
//~ OUTCOME halt "cancel of a suspension inside `shield`"
//~ TRACE inner cut
effect A { once op a() -> Unit; }
effect B { once op b() -> Unit; }
handler HA(mut q: Queue[Unit, once]) for A {
    once a() cont k { push(self.q, k); 1 }
    finally { let k = pop(self.q); cancel k; drop_empty(self.q) }
}
handler Cut for A { once a() cont k { cancel k } }
handler HB[al: Alloc] for B { once b() cont k { let r: Int = shield { resume k(()) }; event("after"); r +% 1 } }
fn main[al: Alloc]() -> Int {
    with x = HA(queue()) {
        with y = HB[al] {
            y.b();
            with z = Cut { z.a() on_abort { event("inner cut") } };
            x.a() on_abort { event("cut") };
            5
        }
    }
}
