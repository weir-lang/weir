// corpus.md §5.S.2 R-loan-glue-field ❌ R-Loan: destroying a value whose drop glue writes through its `&mut n` field ends a shared loan of `n` live across it (hole 6580)
// `destroy s` runs `S`'s glue, which writes `n` through `self.r` (R-Spawn clause 13: glue writes where its value is destroyed), so `w`'s loan `&n` ends and `*w` is R-Loan.
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct S: destruct { r: &mut Int } drop { *self.r = 9 }
fn main() -> Int {
    let n = 0;
    let s = S { r: &mut n };
    let w = &n;
    destroy s;
    *w
}
