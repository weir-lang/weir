// corpus.md §5.S.4 R-loan-release-glue-uses-borrow-read ❌ R-Loan: a struct whose `drop` body only reads through the `&mut n` it holds, destroyed while a shared borrow of `n` taken after it lives: glue that sees the borrow uses it, read or write (R-Loan clause 1; decision 7203)
// Its run is quiet (a read under a shared borrow fires nothing); the rule is about what the glue can see, as Rust's drop check is (E0502).
//~ ERROR R-Loan @9
struct H: destruct { r: &mut Int } drop { let t = *self.r; () }
fn main() -> Int {
    let n = 0;
    let h = H { r: &mut n };
    let w = &n;
    destroy h;
    *w
}
