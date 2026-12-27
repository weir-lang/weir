// corpus.md §5.W.3 R-entry-fact-capture-set-through-a-borrow-of-a-borrow ❌ R-EntryFact: `c` is set after the closure that captured it, to a field of `*b` reached through `z`, a borrow of `b`, so what the closure writes by `c` may be `b.p`
//~ ERROR R-EntryFact @8
//~ UNCHECKED violation fact
struct B: forget { p: Int }
fn run(f: fn() -> Int) -> Int { f() }
fn need(n: Int) -> Int requires n < 4 { n }
fn f(b: &mut B) -> Int { let a = 1; let c = &mut a; let z = &mut b;
    let g = || -> Int { if (*b).p < 4 { *c = 5; need((*b).p) } else { 0 } };
    c = &mut (**z).p; run(g) }
fn main() -> Int { let b = B { p: 2 }; f(&mut b) }
