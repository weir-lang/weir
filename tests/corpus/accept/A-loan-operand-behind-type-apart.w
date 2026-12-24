// corpus.md §5.S.4 A-loan-operand-behind-type-apart ✅ a holder that can borrow nothing behind the operand's `&mut`s keeps no loan of them, and is read after the write
// `Q` holds a `&Bool`, and no part of a `Tok` is one (R-Store clause 4).
//~ OUTCOME value 4
struct Tok: forget { x: Int }
struct Mb: forget { m: &mut Tok }
struct Q: forget { f: &Bool, n: Int }
fn touch(p: &mut Q, a: &mut Mb) -> Unit { (*p).n = (*a).m.x; }
fn main() -> Int {
    let z = true;
    let u = Tok { x: 4 };
    let t = Mb { m: &mut u };
    let p = Q { f: &z, n: 0 };
    touch(&mut p, &mut t);
    t.m.x = 5;
    if *p.f { p.n } else { 0 }
}
