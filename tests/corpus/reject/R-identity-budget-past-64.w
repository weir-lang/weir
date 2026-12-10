// corpus.md §5.D.1 R-identity-budget-past-64 ❌ W-Type: an `S` literal whose `b: Box[heap] P` field is an arena box, after a field `a: L` holding a list of 21 heap boxes
// Decision 12877 (a mutant of the review's diff survived without it). A walk visits at most 64 objects (core.md §8.25): the 21 cells of `a` take three each, so the walk ends before `b` and the run ends (value 1); with 20 cells `region-identity` fires at the literal.
//~ ERROR W-Type @13
//~ UNCHECKED outcome
struct P: forget { x: Int }
enum L: destruct { Nil, Cons(Box[heap] N) }
struct N: destruct { l: L }
struct S: destruct { a: L, b: Box[heap] P }
fn build[al: Alloc[heap]](n: Int) -> L { if n == 0 { Nil } else { let t = build[al](n -% 1); Cons(new[al] N { l: t }) } }
fn main[al: Alloc]() -> Int {
    let l = build[al](21);
    let a = arena[al]();
    let s = with a { S { a: l, b: new[a.alloc] P { x: 1 } } };
    let n = s.b.x;
    destroy s;
    destroy a;
    n
}
