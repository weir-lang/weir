// corpus.md §5.O.1 R-resume-reentered-clause-aborts ❌ R-Bound

// The edges at `resume` (`Ctx::resume_eff`) are the body's to outer handlers and the escaping edges of every clause of this handler, which the resumed body may re-enter by performing on the capability again; `check_with` takes the latter from the silent clause check before the body. Here `h.b()` raises to `t` through `a`'s clause frame, where `l` is live (§8.3). The A edge there has two causes, the resume envelope's A and `t.throw`; both are components of `H`'s bounds, so inference narrows both (decision 126), and `Catch`'s `raise` `throw` supplied for `t` is R-Bound at the `with` (it was R-Edge at `resume` while inference tried one step at a time). Linear monitor. Variant R-resume-reentered-clause-finally.
//~ ERROR R-Bound @14
//~ UNCHECKED violation linear
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
struct L: linear {}
fn eat(l: L) -> Unit { discard l }
effect P { once op a() -> Unit; raise op b() -> !; }
handler H[t: Throw, al: Alloc] for P {
    once a() cont k { let l = L {}; resume k(()); eat(l); () }
    raise b() { t.throw("x") }
}
fn main[al: Alloc]() -> Unit { with t = Catch { with h = H[t, al] { h.a(); h.b() } } }
//| handler Catch for Throw { raise throw(m: Str) { event("caught") } }
//| struct L: linear {}
//| fn eat(l: L) -> Unit { discard l }
//| effect P { once op a() -> Unit; raise op b() -> !; }
//| handler H[t: Throw] for P {
//|     once a() cont k { let l = L {}; resume k(()); eat(l); () }
//|     raise b() { t.throw("x") }
//| }
//| fn main() -> Unit { with t = Catch { with h = H[t] { h.a(); h.b() } } }
