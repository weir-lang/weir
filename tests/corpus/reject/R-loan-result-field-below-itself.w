// corpus.md §5.S.3 R-loan-result-field-below-itself ❌ R-Loan clause 30: a field of what a call returned, and another field of what the same call returned later, taken through the first: the second lies inside the first
// `keep` is `cur.a` of one pass's `cur`, and `cur.b` lies below `keep`, since `first(keep)` made this pass's `cur`: their steps below `first`'s result differ (`a`, `b`) and say nothing, two results of one site apart only where neither was reached through the other's fields (decision 16442).
// The refused call writes below `keep`, so it ends the loan `cur` holds too, which `cur.b` was only taken through, and the next pass reads `cur` (decision 16730).
//~ ERROR R-Loan @14
//~ ERROR R-Loan @16
//~ UNCHECKED violation noalias
struct L: destruct { a: Option<Box[heap] L>, b: Int }
fn first(x: &mut Option<Box[heap] L>) -> &mut L { match &mut *x { Some(p) => &mut **p, None => loop {} } }
fn both(x: &mut Option<Box[heap] L>, y: &mut Int) -> Unit { match &mut *x { Some(p) => { p.b = 7 }, None => () }; *y = 8 }
fn main[al: Alloc, fr: Free]() -> Int {
    let l = L { a: Some<Box[heap] L>(new[al] L { a: Some<Box[heap] L>(new[al] L { a: None<Box[heap] L>, b: 3 }), b: 2 }), b: 1 };
    let cur = &mut l;
    for i in 0..2 {
        let keep = &mut cur.a;
        cur = first(keep);
        both(keep, &mut cur.b)
    };
    let r = l.b;
    destroy l; r
}
