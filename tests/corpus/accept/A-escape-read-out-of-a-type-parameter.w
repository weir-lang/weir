// corpus.md §5.K.67 A-escape-read-out-of-a-type-parameter ✅ R-Store clause 19: a generic function hands back the `T` its parameter pointed to, no borrow of that storage: the caller writes it, and uses what it got
//~ OUTCOME value 7
struct S: forget { p: &Int, n: Int }
fn cp<T: copy>(m: &T) -> T { *m }
fn sw<T: copy>(m: &mut T, v: T) -> T { let o = *m; *m = v; o }
fn cs<T: copy>(m: &mut T, v: T) -> T { let a = sw<T>(m, v); sw<T>(m, a) }
fn main() -> Int {
    let x = 1; let y = 2;
    let m = &x;
    let a = sw<&Int>(&mut m, &y); m = &x;
    let b = cp<&Int>(&m); m = &y;
    let s = S { p: &y, n: 0 };
    let c = cs<&Int>(&mut s.p, &x); s.p = &y; s.n = 1;
    *a +% *b +% *c +% *m +% *s.p
}
