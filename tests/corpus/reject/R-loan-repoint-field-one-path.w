// corpus.md §5.S.2 R-loan-repoint-field-one-path ❌ R-Loan: `h.r` is re-pointed on one path only, so after the join `h` holds both loans and the write through `h.r` may land on `n`, ending `s` (decision 9390)
// The store replaces what `h` holds on the path that runs it (R-Store clause 1); the paths join what each holds, so `*h.r` points at `n` or `k` and the write ends `s` (R-Loan clause 15). Unchecked, the path that skips the re-point writes `n` and frozen-referent reports `*s`.
//~ ERROR R-Loan @14
//~ UNCHECKED violation frozen-referent
struct S1: forget { r: &mut Int }
fn main() -> Int {
    let c = false;
    let n = 1;
    let k = 9;
    let h = S1 { r: &mut n };
    let s = &*h.r;
    if c { h.r = &mut k; } else { () };
    *h.r = 22;
    *s
}
