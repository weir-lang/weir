// corpus.md §5.L.4 R-reinit-moved-local ❌ R-Loan

// As R-reinit-borrow-revived with `x` moved into a call and assigned again. `x` is moved out and assigned again: `r` borrowed the moved value, not the new one.
//~ ERROR R-Loan @12
struct B: forget { v: Int }
fn take(b: B) -> Int { b.v }
fn main() -> Int {
    let x = B { v: 1 };
    let r = &x;
    let m = take(x);
    x = B { v: 2 };
    r.v +% m
}
