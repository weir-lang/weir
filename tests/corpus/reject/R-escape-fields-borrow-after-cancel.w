// corpus.md §5.L.4 R-escape-fields-borrow-after-cancel ❌ R-Escape
// The `once` clause borrows `p` from what `*self.src` borrows (`s`) and reads it after `cancel k`; the cancel unwinds the body, whose guard destroys `s`. The code after `cancel` runs at the `with`'s exit on that abort path, which now checks the instance's joined origins (decision 344, R-Escape clause 6). The same program with `resume k(())` for `cancel k` is rejected too: the declared kind `once` admits the cancel. Object-liveness monitor.
//~ ERROR R-Escape @18
//~ UNCHECKED violation object-liveness
struct S: forget { x: Int }
effect Yield { once op yield_(v: Int) -> Unit; }
handler Gen(src: &S) for Yield {
    once yield_(v: Int) cont k {
        let p = &(*self.src).x;
        cancel k;
        let y = *p;
        event("after");
        ()
    }
}
fn main() -> Unit {
    let s = S { x: 7 };
    with g = Gen(&s) {
        g.yield_(1) on_abort {
            destroy s;
        }
    }
}
