// corpus.md §5.P.3 R-canon-pub-callee-halts-foreign ❌ R-Canon: a canonical clause calls a `pub fn` that hands a panicking callback to an `extern "C"` function

// A-canon-pub-callee-panic with a callee whose body needs its `Panic` to halt, which its undeclared bound infers (decision 16320): the row may supply one that unwinds. Unchecked, the panic crosses the foreign frame.
//~ ERROR R-Canon @9
//~ UNCHECKED violation foreign-unwind
effect Test<Self_> { fallible op test(__self: &Self_, i: Int) -> Bool row { Panic }; }
struct Clo: forget copy { n: Int }
handler CloTest[p: Panic] for Test<Clo> { fallible test(__self: &Clo, i: Int) { ffi[p](i) == __self.n } }
canon Test<Clo> = CloTest;
fn any<P: copy canon(Test)>[p: Panic](t: P) -> Bool {
    for i in 0..12 { if with h = canon Test<P>[p] { h.test(&t, i) } { return true } else { () } };
    false
}
handler CatchPanic for Panic { raise panic(m: Str) { event("caught"); false } }
extern "C" fn apply(n: Int, f: fn(Int) -> Int) -> Int with {} { f(n) }
pub fn ffi[p: Panic](i: Int) -> Int { let f = |n: Int| -> Int { if n > 9 { p.panic("cb") } else { n } }; apply(i, f) }
fn main() -> Bool { with cp = CatchPanic { any<Clo>[cp](Clo { n: 12 }) } }
