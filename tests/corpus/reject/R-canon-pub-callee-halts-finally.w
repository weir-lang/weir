// corpus.md §5.P.3 R-canon-pub-callee-halts-finally ❌ R-Canon: a canonical clause calls a `pub fn` whose handler's `finally` panics

// A-canon-pub-callee-panic with a callee whose body needs its `Panic` to halt, which its undeclared bound infers (decision 16320): the row may supply one that unwinds. Unchecked, the `finally` panics while a panic unwinds through it.
//~ ERROR R-Canon @9
//~ UNCHECKED violation cleanup-escape
effect Test<Self_> { fallible op test(__self: &Self_, i: Int) -> Bool row { Panic }; }
struct Clo: forget copy { n: Int }
handler CloTest[p: Panic] for Test<Clo> { fallible test(__self: &Clo, i: Int) { fin[p](i) == __self.n } }
canon Test<Clo> = CloTest;
fn any<P: copy canon(Test)>[p: Panic](t: P) -> Bool {
    for i in 0..12 { if with h = canon Test<P>[p] { h.test(&t, i) } { return true } else { () } };
    false
}
handler CatchPanic for Panic { raise panic(m: Str) { event("caught"); false } }
effect Tick { tail op tick() -> Unit; }
handler T[p: Panic](n: Int) for Tick { tail tick() { () } finally { if self.n > 9 { p.panic("in cleanup") } else { () } } }
pub fn fin[p: Panic](i: Int) -> Int { with t = T[p](i) { t.tick(); if i > 9 { p.panic("oob") } else { i } } }
fn main() -> Bool { with cp = CatchPanic { any<Clo>[cp](Clo { n: 12 }) } }
