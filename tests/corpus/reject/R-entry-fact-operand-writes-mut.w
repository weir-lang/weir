// corpus.md §5.W.3 R-entry-fact-operand-writes-mut ❌ R-EntryFact
// The facts where the arguments begin stand only when evaluating them writes nothing: an operand that assigns `w.n` before `&mut w` is borrowed falsifies `4 <= w.n` before `f` starts, whether it is the other operand or the borrowed one itself. Unchecked, `f` is entered with `w.n = 0` and the `fact` monitor fires (decision 8781).
//~ ERROR R-EntryFact @11
//~ ERROR R-EntryFact @14
//~ UNCHECKED violation fact
struct S: forget { n: Int }
fn f(s: &mut S, v: &mut S) -> Int requires v.n >= 4 { v.n }
fn main() -> Int {
    let w = S { n: 5 };
    let t = S { n: 0 };
    let a = if 4 <= w.n { f({ w.n = 0; &mut t }, &mut w) } else { 0 };
    let v = S { n: 5 };
    let s = S { n: 0 };
    let b = if 4 <= v.n { f(&mut s, { v.n = 0; &mut v }) } else { 0 };
    a +% b
}
