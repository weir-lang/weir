// corpus.md §5.D.1 R-sig-origin-field-storage ❌ R-Loan: `r = pickx(&*p)`, declared `-> &{p.x} Int`, borrows `*p` itself, and `p.x = 5` ends that borrow before `*r` (decision 16734)
// A declared field path was read as what the field holds borrows of, so of an `Int` field the result held nothing: no loan of its own, no storage of a dead local. Unchecked, frozen-referent reports the read.
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
struct P: forget { x: Int, y: Int }
fn pickx(p: &P) -> &{p.x} Int { &p.x }
fn go(p: &mut P) -> Int {
    let r = pickx(&*p); p.x = 5; *r
}
fn main() -> Int { let w = P { x: 1, y: 2 }; go(&mut w) }
