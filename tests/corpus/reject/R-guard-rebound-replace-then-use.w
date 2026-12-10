// corpus.md §5.L.4 R-guard-rebound-replace-then-use ❌ R-Loan
// The guarded expression re-points `m` from `b1` to `b2` and makes `r` borrow `b2.hp`; the guard's `replace(m, …)`, checked where `m` still pointed to `b1`, swaps `b2`'s box out and destroys it, then reads `*r`. On the abort path the guard writes what `m` points to there, so it ends the loan `&b2.hp` (decision 705).
//~ ERROR R-Loan @14
//~ UNCHECKED violation object-liveness
struct GE: forget { hp: Int, atk: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[al: Alloc, f: Free]() -> Int {
    let b1 = new[al] GE { hp: 1, atk: 0 };
    let b2 = new[al] GE { hp: 2, atk: 0 };
    let s = 0;
    let r = &s;
    let m = &mut b1;
    with c = Catch {
        { m = &mut b2; r = &b2.hp; c.throw("x") } on_abort { let o = replace(m, new[al] GE { hp: 3, atk: 0 }); destroy o; let v = *r; () };
    };
    destroy b1;
    destroy b2;
    0
}
