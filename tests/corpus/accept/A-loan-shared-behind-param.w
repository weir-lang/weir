// corpus.md §5.L.4 A-loan-shared-behind-param ✅ R-Loan clauses 15, 17: a callee stores `src` behind its other parameter, and the two are handed on together again: writing through `&mut One`, `&mut &Int` or `&mut Option<&Int>` never lands behind the shared borrow stored there
//~ OUTCOME value 8
struct One: forget { k: &Int, n: Int }

fn one(src: &Int, o: &mut One) -> Unit { (*o).k = src; (*o).n = (*o).n +% *src; }
fn bare(src: &Int, o: &mut &Int) -> Unit { *o = src; }
fn opt(src: &Int, o: &mut Option<&Int>) -> Unit { *o = Some<&Int>(src); }

fn all(src: &Int, a: &mut One, b: &mut &Int, c: &mut Option<&Int>) -> Unit {
    one(src, a);
    one(src, a);
    bare(src, b);
    bare(src, b);
    opt(src, c);
    opt(src, c)
}

fn main() -> Int {
    let x = 2;
    let z = 0;
    let a = One { k: &z, n: 0 };
    let b = &z;
    let c = None<&Int>();
    all(&x, &mut a, &mut b, &mut c);
    let last = match c { Some(p) => *p, None => 0 };
    a.n +% *b +% last
}
