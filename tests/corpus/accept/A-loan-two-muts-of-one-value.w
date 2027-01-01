// corpus.md §5.S.3 A-loan-two-muts-of-one-value ✅ R-Loan clause 30: the two `&mut`s of one value are used in turn: read by field, behind an `&mut`, handed on together, moved out, joined from two branches and bound by a pattern (value 31)
//~ OUTCOME value 31
struct P: forget { v: Int }
struct H: forget { l: &mut P, r: &mut P }
enum E: forget { Two(&mut P, &mut P), No }
fn two(l: &mut P, r: &mut P) -> H { H { l: l, r: r } }
fn pair(l: &mut P, r: &mut P) -> E { Two(l, r) }
fn both(p: &mut P, q: &mut P) -> Unit { p.v = q.v; q.v = 7; p.v = 8; }
fn behind(h: &mut H) -> Unit { let l = &mut *h.l; let r = &mut *h.r; l.v = 1; r.v = 2; l.v = r.v; both(h.l, h.r) }
fn by(c: Bool, h: &mut H) -> Unit { let l = if c { &mut *h.l } else { &mut *h.l }; let r = &mut *h.r; l.v = 5; r.v = 6; l.v = r.v; }
fn main() -> Int {
    let s = P { v: 1 }; let u = P { v: 2 };
    let h = two(&mut s, &mut u);
    behind(&mut h); by(true, &mut h);
    let l = h.l; let r = h.r;
    l.v = 3; r.v = 4; l.v = r.v;
    match pair(&mut s, &mut u) { Two(a, b) => { a.v = 10; b.v = 11; a.v = a.v +% b.v; () }, No => () };
    s.v +% 10
}
