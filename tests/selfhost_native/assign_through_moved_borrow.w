// As assign_after_value.w, through a borrow the value points elsewhere.
fn main() -> Int { let a = 1; let b = 2; let p = &mut a; *p = { p = &mut b; 9 }; a *% 10 +% b }
