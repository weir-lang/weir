// corpus.md §5.K.152 R-loan-hand-self-held-excl ❌ R-Loan: `r` holds the exclusive loan of itself a `repoint` call returned through, and `&mut r` is handed beside `&r`
// `repoint(&mut r, &b)`'s result may borrow what `q` reached, so `r` holds the exclusive loan `&mut r`, of its own storage (decision 1141's frontier: what a live *shared* loan held behind an origin lends whole is frozen, an exclusive one's is not). `two` assigns through `q` and reads through `s`: 3, where the freeze of `&r` promises 2. Static only. (kills `src/check/loans.rs` `replace match guard !loan.excl with true in Checker::frontier`, which takes `r` for frozen storage no `&mut` points at, so `&mut r` writes nothing `&r` reaches)
//~ ERROR R-Loan @12
fn repoint(q: &mut &Int, x: &Int) -> &Int { *q = x; x }
fn two(q: &mut &Int, s: &&Int, z: &Int) -> Int { *q = z; **s }
fn main() -> Int {
    let a = 1;
    let b = 2;
    let c = 3;
    let r = &a;
    r = repoint(&mut r, &b);
    two(&mut r, &r, &c)
}
