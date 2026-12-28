// corpus.md §5.D.1 R-loan-closure-with-a-loop-ends-its-own-capture ❌ R-Loan: `twice` runs `c` again, and the loop in `c` ends the box that the `&mut` it came with points into
//~ ERROR R-Loan @10
//~ UNCHECKED violation object-liveness
struct S: destruct { a: Int, b: Box[heap] Int }
fn twice(f: fn() -> Unit) -> Unit { f(); f(); }
fn main[al: Alloc[heap], fr: Free]() -> Int {
    let s = S { a: 1, b: new[al] (1) };
    let k = &mut s;
    let j = &mut *k.b;
    let c = || -> Unit {
        *j = 2;
        for i in 0usize..2usize { let old = replace(&mut k.b, new[al] (5)); destroy[fr] old; };
    };
    twice(c);
    let n = s.a;
    destroy[fr] s;
    n
}
