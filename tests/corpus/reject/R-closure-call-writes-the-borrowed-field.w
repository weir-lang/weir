// corpus.md §5.K.208 R-closure-call-writes-the-borrowed-field ❌ R-Loan: A-closure-call-writes-beside-a-borrow's neighbour: the closure also writes the field the borrow is of, through a callee
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct P: forget { x: Int, y: Int }
fn set(a: &mut Int) -> Unit { *a = 9 }
fn main() -> Int {
    let p = P { x: 1, y: 2 };
    let c = || -> Unit { p.x = 3; set(&mut p.y) };
    let r = &p.y;
    c(); *r
}
