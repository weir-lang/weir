// corpus.md §5.S.3 A-loan-result-fields ✅ R-Loan clause 30: two fields of what a call's `&mut` result points to are apart, though no path says where that is: borrowed at once, handed together, below a payload of one, a payload's two fields, a field read beside a write of another, through a second call, and in a loop that takes the result anew
// `r.v` and `r.w` lie at one unknown path, `[?]`, with their own steps below it (decision 16442).
//~ OUTCOME value 131
struct T: forget { a: Int, b: Int }
enum E: forget { Two(T, T), Off }
struct S: forget { v: T, w: T, e: E, k: Int }
fn id(s: &mut S) -> &mut S { s }
fn left(t: &mut T) -> &mut Int { &mut t.a }
fn tot(x: &mut T, y: &mut T) -> Int { x.a = x.a +% 1; y.b = y.b +% 2; x.a +% y.b }
fn bump(x: &mut Int, by: &Int) -> Unit { *x = *x +% *by }
fn main() -> Int {
    let s = S { v: T { a: 1, b: 2 }, w: T { a: 3, b: 4 }, e: Two(T { a: 5, b: 6 }, T { a: 7, b: 8 }), k: 9 };
    let r = id(&mut s);
    let n = tot(&mut r.v, &mut r.w);
    let x = &mut r.v;
    let y = &mut r.w;
    x.a = 10; y.a = 20;
    n = n +% x.a +% y.a;
    let held = &r.v;
    r.k = 30;
    n = n +% held.a +% r.k;
    match &mut r.e {
        Two(p, q) => { p.a = 1; q.a = 2; n = n +% tot(p, q) +% p.a; bump(&mut r.k, &r.w.a) },
        Off => ()
    };
    let l = left(&mut r.v);
    r.w.a = 4;
    *l = 6;
    n = n +% *l;
    for i in 0..3 {
        let c = id(&mut s);
        bump(&mut c.k, &c.v.b);
        n = n +% tot(&mut c.w, &mut c.v) -% i;
    };
    n
}
