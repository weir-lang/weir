// corpus.md §5.L.4 A-loan-mut-behind-inner ✅ R-Loan clause 21: `&mut *t`, `t: &mut &mut Int`, lends the `&mut` there, so a borrow or a write of `**t` on another path does not end it, and a later write through it is the next writer
//~ OUTCOME value 27
fn read(t: &mut &mut Int) -> Int { let u = &mut *t; let p = &**t; let n = *p; **u = 22; n }
fn write(t: &mut &mut Int) -> Unit { let u = &mut *t; **t = 1; **u = **u +% 4 }
fn main() -> Int { let n = 0; let m = &mut n; let a = read(&mut m); let b = *m; write(&mut m); a +% b +% *m }
