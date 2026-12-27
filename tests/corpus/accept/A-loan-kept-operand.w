// corpus.md §5.D.1 A-loan-kept-operand ✅ value 9: R-loan-kept-operand's neighbours: a result that holds no loan of the operand ends none, and one that does ends none of another field, nor what is read before (decision 16735)
//~ OUTCOME value 9
struct P: forget { x: Int, y: Int }
fn ro(x: &mut Int) -> &Int { &*x }
fn get(x: &mut Int) -> Int { *x }
fn main() -> Int {
    let a = P { x: 1, y: 2 };
    let w = &mut a.y;
    let p = ro(&mut a.x);
    *w = 3;
    let n = *w +% *p;
    let v = &mut a.x;
    let g = get(&mut a.x);
    *v = 4;
    n +% g +% a.x
}
