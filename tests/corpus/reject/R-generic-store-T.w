// corpus.md §5.V R-generic-store-T ❌ R-Escape
// An abstract `T` (unless `T: copy`) counts as carrying an `&mut` borrow (`Index::has_mut_borrow_in`), so `write_back` at `put<&Int>(&mut q, &x)` adds `&x`'s origin to `q`, through `put`'s `m: &mut T`, and the inner block end rejects `q` holding a borrow of `x` (R-Escape; borrow-liveness monitor). `pass_val<T>(m, &x)` sees `m` only at its own `T` and takes no capability, so it can store nothing into `m`: no write-back there (decision 1840; R-Store @8 before).
//~ ERROR R-Escape @13
//~ UNCHECKED violation borrow-liveness
fn pass_val<T: forget>(m: T, r: &Int) -> Unit { forget m }
fn hold_local<T: forget>(m: T) -> Unit {
    { let x = 5; pass_val<T>(m, &x) }
}
fn put<T: copy>(m: &mut T, v: T) -> Unit { *m = v }
fn main() -> Int {
    let y = 1;
    let q = &y;
    { let x = 5; put<&Int>(&mut q, &x) };
    *q
}
