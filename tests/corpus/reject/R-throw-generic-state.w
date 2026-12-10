// corpus.md §5.V R-throw-generic-state ❌ R-Escape, R-HandOut
// A `raise` clause of `Throw<&G>` returning `e` depends on the perform site's frame (which unwound), and `finally`'s `p = &self.g` depends on the field `self.g`, which `let g = self.g; destroy g` ends before `t.throw(p)` uses `p` (R-Escape at the use, decision 260; object-liveness monitor). Since decision 3660 the clause's value is also judged where it leaves, as a hand-out of a node gone on every path (R-HandOut).
//~ ERROR R-Escape @11
//~ ERROR R-Escape @13
//~ ERROR R-HandOut @13
//~ UNCHECKED violation object-liveness
struct G: destruct { v: Int } drop { event("drop") }
effect E { tail op nop() -> Unit; }
handler H[t: Throw<&G>](g: G) for E {
    tail nop() { () }
    finally { let p = &self.g; let g = self.g; destroy g; t.throw(p) }
}
handler CatchRef(d: &G) for Throw<&G> { raise throw(e: &G) { e } }
fn main() -> Int {
    let d = G { v: 1 };
    let r = with t = CatchRef(&d) {
        with e = H[t](G { v: 5 }) { &d }
    };
    let v = r.v;
    destroy d;
    v
}
