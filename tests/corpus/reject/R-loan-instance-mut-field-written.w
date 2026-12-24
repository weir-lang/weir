// corpus.md §5.K.184 R-loan-instance-mut-field-written ❌ R-Loan clause 2: the boundary of A-loan-instance-shared-field-unwritten, a borrow of what the `&mut` field lends, held across a perform that writes it
//~ ERROR R-Loan @14
// `c` is lent exclusively, so the perform's write ends the loan `r` holds.
//~ UNCHECKED violation frozen-referent
struct Cfg: forget { width: Int }
struct Cur: forget { src: &Slice u8, at: Int }
effect Lex { tail op step() -> Unit; }
handler Lexer(mut c: &mut Cur, cfg: &Cfg) for Lex { tail step() { (*self.c).at = (*self.cfg).width; } }
fn main() -> Int {
    let cfg = Cfg { width: 3 };
    let b: Array[1] u8 = array_repeat(1u8, 1);
    let c = Cur { src: array_view(&b), at: 0 };
    let m = &mut c;
    with l = Lexer(&mut *m, &cfg) { let r = &(*m).at; l.step(); *r }
}
