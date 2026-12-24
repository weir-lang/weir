// corpus.md §5.S.4 A-loan-operand-behind-closure-by-name ✅ value 8: a closure called by name on `&mut p` and `&mut t` writes through both and stores no borrow
// Its body runs at the call on what its operands lend, so a borrow it stored would take its own loan there: the call hands `p` none for it (W-ClosureBorrow clause 4).
//~ OUTCOME value 8
struct Tok: forget { x: Int }
struct Mb: forget { m: &mut Tok }
struct P: forget { f: &Tok, n: Int }
fn main() -> Int {
    let z = Tok { x: 7 }; let u = Tok { x: 4 };
    let t = Mb { m: &mut u }; let p = P { f: &z, n: 0 };
    let step = |p: &mut P, a: &mut Mb| -> Unit { (*(*a).m).x = 5; (*p).n = 3; };
    step(&mut p, &mut t);
    p.n +% t.m.x
}
