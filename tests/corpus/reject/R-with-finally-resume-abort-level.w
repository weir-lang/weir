// corpus.md §5.K.24 R-with-finally-resume-abort-level ❌ R-OnAbort
// `H`'s `finally` resumes the parked body, which aborts to `c` (a local `with`) or through `t`: its abort edges are the body's, each with that edge's causes, so `f`'s summary says it aborts only through `t` (`throw`), and `main`'s call takes no A edge to `u0`, past live linear `l`. The R-OnAbort at the `resume` (an abort crossing `H`'s `with` runs `finally` as cleanup) is `f`'s own. (kills `src/check/eff.rs:814:58: replace == with != in Eff::rename`, `src/check/eff.rs:813:40: replace match guard to_a with false in Eff::rename`)
//~ ERROR R-OnAbort @8
struct L: linear { x: Int }
effect E { once op e() -> Unit; }
handler H(mut q: Queue[Unit, once]) for E {
    once e() cont k { push(self.q, k) }
    finally { let k = pop(self.q); resume k(()) on_abort { drop_empty(self.q) }; drop_empty(self.q) }
}
handler Catch for Throw shared { raise throw(m: Str) { () } }
fn f[t: Throw]() -> Unit {
    with c = Catch {
        with h = H(queue()) { h.e(); if coin() { c.throw("x") } else { t.throw("y") } }
    }
}
fn main() -> Int {
    with u0 = Catch {
        let l = L { x: 1 };
        with t0 = Catch { f[t0]() };
        discard l
    };
    0
}
