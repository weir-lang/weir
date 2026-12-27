// corpus.md §5.K.207 R-loan-closure-return-goes-on ❌ R-Loan: a closure that has a `return` writes a local on its other way out, which ends a borrow of the local
// The code after the call follows each end of the closure's body, not only its last line. (decision 16711).
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
fn f(k: Int) -> Int {
    let seen = 0;
    let skip = |x: Int| -> Unit { if x == 0 { return } else {}; seen = x };
    let z = &seen;
    skip(k);
    *z
}
fn main() -> Int { f(2) }
