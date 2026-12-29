// corpus.md §5.K.208 A-entry-fact-other-parameter-written-by-a-closure ✅ R-EntryFact: a closure handed on writes `q.n`, and the fact is about `p.n` (value 3)
// Found by breaking the self-hosted check: with a mutant of `is_unknown` (prove.weir) it told otherwise, and no case of a bounded pass showed it.
//~ OUTCOME value 3
fn need(x: Int) -> Int requires x < 10 { x }
struct S: forget { n: Int, m: Int }
fn run(f: fn() -> Unit) -> Unit { f() }
fn f(p: &mut S, q: &mut S) -> Int {
    if p.n < 10 { let f = || -> Unit { q.n = 99; }; run(f); need(p.n) } else { 0 }
}
fn main() -> Int { let a = S { n: 3, m: 4 }; let b = S { n: 5, m: 6 }; f(&mut a, &mut b) }
