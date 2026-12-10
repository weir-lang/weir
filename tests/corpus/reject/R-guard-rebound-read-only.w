// corpus.md §5.L.4 R-guard-rebound-read-only ❌ R-Loan: `r = &b2.hp`, taken while `m` holds `&mut b2`, ends that `&mut`, so the guard's read `m.hp` uses an ended loan (decisions 705, 7190)
// Until decision 7190 only a write ended a loan, and the guard only reads through `m`: the program was accepted. R-Loan clause 14 now holds both ways, as in Rust. A-guard-rebound-read-only keeps 705's point through the reborrow `r = &m.hp`.
//~ ERROR R-Loan @13
struct GE: forget { hp: Int, atk: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[al: Alloc, f: Free]() -> Int {
    let b1 = new[al] GE { hp: 1, atk: 0 };
    let b2 = new[al] GE { hp: 2, atk: 0 };
    let s = 0;
    let r = &s;
    let m = &mut b1;
    with c = Catch {
        { m = &mut b2; r = &b2.hp; c.throw("x") } on_abort { let w = m.hp; let v = *r; () };
    };
    destroy b1;
    destroy b2;
    0
}
