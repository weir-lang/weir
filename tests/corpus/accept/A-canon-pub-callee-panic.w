// corpus.md §5.P.3 A-canon-pub-callee-panic ✅ R-Canon: a canonical clause calls a `pub fn at[p: Panic]` that needs no halt, installed under `CatchPanic` and under the root (value true)

// A canonical handler is checked with each row capability at its effect's least signature, `panic: raise` (R-Canon clause 3), which a `pub` callee's assumed `panic: terminal` refused before decision 16320. One clause runs under both kinds: the first `any` unwinds to `CatchPanic`, the second finds 2.
//~ OUTCOME value true
//~ TRACE caught
effect Test<Self_> { fallible op test(__self: &Self_, i: Int) -> Bool row { Panic }; }
struct Clo: forget copy { n: Int }
handler CloTest[p: Panic] for Test<Clo> { fallible test(__self: &Clo, i: Int) { at[p](i) == __self.n } }
canon Test<Clo> = CloTest;
fn any<P: copy canon(Test)>[p: Panic](t: P) -> Bool {
    for i in 0..12 { if with h = canon Test<P>[p] { h.test(&t, i) } { return true } else { () } };
    false
}
handler CatchPanic for Panic { raise panic(m: Str) { event("caught"); false } }
pub fn at[p: Panic](i: Int) -> Int { if i > 9 { p.panic("oob") } else { i } }
fn main[p: Panic]() -> Bool {
    let a = with cp = CatchPanic { any<Clo>[cp](Clo { n: 12 }) };
    if a { false } else { any<Clo>[p](Clo { n: 2 }) }
}
