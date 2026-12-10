// corpus.md §5.S.2 R-loan-excl-call-result-field ❌ R-Loan `let r = get(&mut s); let q = &s.c.y; (*r).y = 5; *q` with `get` returning `&mut (*s).c`: the write lands in `s.c`, not `s.y`
// The write through `r` ended no loan of `s.c.y`, since the field read through the call's result was given the argument's place's path (decision 1311). Static only: `*q` reads 5 where the freeze promises 2.
//~ ERROR R-Loan @11
struct T: forget { x: Int, y: Int }
struct S: forget { c: T, d: Int }
fn get(s: &mut S) -> &mut T { &mut (*s).c }
fn main() -> Int {
    let s = S { c: T { x: 1, y: 2 }, d: 3 };
    let r = get(&mut s);
    let q = &s.c.y;
    (*r).y = 5;
    *q
}
