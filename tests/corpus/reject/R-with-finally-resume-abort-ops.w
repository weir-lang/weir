// corpus.md §5.K.24 R-with-finally-resume-abort-ops ❌ R-OnAbort: R-with-finally-resume-abort-level with a two-op effect: `f`'s summary names the op its abort goes through
// `H`'s `finally` resumes the parked body, which aborts to `c` (a local `with`) or through `t.a` (`fallible`): renamed at `H`'s `with`, each abort edge of the resumed body keeps its own causes, so `f`'s summary says it aborts through `t.a` alone, and `main`'s call, given `A2`, whose `a` is `tail`, takes no A edge to `t0` across live linear `l`. With the causes of the other edge (`c`'s, no capability parameter's), the summary would abort through every op of `t`, `b` (`raise`) among them, and the call would be R-Edge (decision 6173; kills `src/check/eff.rs:1507:58: replace == with != in Eff::rename`, the line since `Eff::raises`).
//~ ERROR R-OnAbort @9
struct L: linear { x: Int }
effect E { once op e() -> Unit; }
effect T2 { fallible op a() -> Unit; raise op b() -> Unit; }
handler H(mut q: Queue[Unit, once]) for E {
    once e() cont k { push(self.q, k) }
    finally { let k = pop(self.q); resume k(()) on_abort { drop_empty(self.q) }; drop_empty(self.q) }
}
handler Catch for Throw shared { raise throw(m: Str) { () } }
handler A2 for T2 { tail a() { () } raise b() { () } }
fn f[t: T2]() -> Unit {
    with c = Catch {
        with h = H(queue()) { h.e(); if coin() { c.throw("x") } else { t.a() } }
    }
}
fn main() -> Int {
    with t0 = A2 {
        let l = L { x: 1 };
        f[t0]();
        discard l
    };
    0
}
