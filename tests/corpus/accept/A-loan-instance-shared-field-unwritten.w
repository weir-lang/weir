// corpus.md §5.K.184 A-loan-instance-shared-field-unwritten ✅ R-Loan clause 2: a handler's clauses write through its `&mut` field, never what its `&` field alone lends, so the loan `&cfg` outlives each perform
// What an instance writes has no one type; storage only its shared loans lend is frozen (W-Type clause 15). The perform ended `&cfg`, and the next was R-Loan.
//~ OUTCOME value 6
struct Cfg: forget { width: Int }
struct Cur: forget { src: &Slice u8, at: Int }
effect Lex { tail op step() -> Unit; }
handler Lexer(mut c: &mut Cur, cfg: &Cfg) for Lex { tail step() { (*self.c).at = (*self.c).at +% (*self.cfg).width; } }
fn main() -> Int {
    let cfg = Cfg { width: 3 };
    let b: Array[1] u8 = array_repeat(1u8, 1);
    let c = Cur { src: array_view(&b), at: 0 };
    with l = Lexer(&mut c, &cfg) { l.step(); l.step() };
    c.at
}
