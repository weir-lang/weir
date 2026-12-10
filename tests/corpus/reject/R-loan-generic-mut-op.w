// corpus.md §5.S.2 R-loan-generic-mut-op ❌ R-Loan: an `&mut` handed at a type parameter a capability's effect names, which the callee hands to an op whose clause writes it (hole 6584)
// `go<T>[c: Poke<T>]` performs `c.poke(x)`; the handler `Pk` instantiates `T` at `&mut Int` and writes `*x`. A type parameter an effect argument names is seen by the clauses (`seen_tparams`), so the call of `go<&mut Int>` writes everything through `&mut o` (decision 6584) and `*t` is R-Loan; unchecked, frozen-referent observes the clause's write.
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
effect Poke<T> { tail op poke(x: T) -> Int; }
handler Pk for Poke<&mut Int> { tail poke(x: &mut Int) { *x = 6; 0 } }
fn go<T>[c: Poke<T>](x: T) -> Int { c.poke(x) }
fn main() -> Int {
    let o = 5;
    let t = &o;
    let n = with c = Pk { go<&mut Int>[c](&mut o) };
    let m = *t;
    n +% m
}
