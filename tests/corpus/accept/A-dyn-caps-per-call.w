// corpus.md §5.W.18 A-dyn-caps-per-call ✅ R-Dyn: one literal called under two handlers: its capability is a parameter supplied at each call (value 26, trace `log, log`)

// The closure captures `k` and no capability: `l` is supplied at each call, so the `Print` and `Quiet` installations each take their own edges (R-Dyn clause 2; R-Call unchanged).
//~ OUTCOME value 26
//~ TRACE log, log
effect Log { tail op log(x: Int) -> Unit; }
handler Print for Log { tail log(x: Int) { event("log") } }
handler Quiet for Log { tail log(x: Int) { () } }
fn run[l: Log](f: &Box[_] dyn fn[l: Log](Int) -> Int) -> Int {
    f[l](1) +% f[l](2)
}
fn main[al: Alloc, fr: Free]() -> Int {
    let k = 5;
    let f = dyn[al] fn[l: Log] |x: Int| -> Int { l.log(x); x +% k };
    let a = with p = Print { run[p](&f) };
    let b = with q = Quiet { run[q](&f) };
    destroy f;
    a +% b
}
