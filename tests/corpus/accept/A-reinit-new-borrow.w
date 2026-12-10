// corpus.md §5.L.4 A-reinit-new-borrow ✅ R-Escape

// A borrow taken after the re-initialisation borrows the new value. `r2` borrows the value `x` holds after it was assigned again.
struct B: forget { v: Int }
fn take(b: B) -> Int { b.v }
fn main() -> Int {
    let x = B { v: 1 };
    let r = &x;
    let m = take(x);
    x = B { v: 2 };
    let r2 = &x;
    r2.v +% m
}
