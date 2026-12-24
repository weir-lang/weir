// corpus.md §5.P.3 R-canon-pub-callee-halts-linear ❌ R-Canon: a canonical clause calls a `pub fn` that holds a linear value across its panic

// A-canon-pub-callee-panic with a callee whose body needs its `Panic` to halt, which its undeclared bound infers (decision 16320): the row may supply one that unwinds. Unchecked, the panic unwinds past the live `tx`.
//~ ERROR R-Canon @9
//~ UNCHECKED violation linear
effect Test<Self_> { fallible op test(__self: &Self_, i: Int) -> Bool row { Panic }; }
struct Clo: forget copy { n: Int }
handler CloTest[p: Panic] for Test<Clo> { fallible test(__self: &Clo, i: Int) { commit[p](i) == __self.n } }
canon Test<Clo> = CloTest;
fn any<P: copy canon(Test)>[p: Panic](t: P) -> Bool {
    for i in 0..12 { if with h = canon Test<P>[p] { h.test(&t, i) } { return true } else { () } };
    false
}
handler CatchPanic for Panic { raise panic(m: Str) { event("caught"); false } }
struct Tx: linear { n: Int }
pub fn commit[p: Panic](i: Int) -> Int { let tx = Tx { n: i }; let v = if i > 9 { p.panic("oob") } else { i }; discard tx; v }
fn main() -> Bool { with cp = CatchPanic { any<Clo>[cp](Clo { n: 12 }) } }
