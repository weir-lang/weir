// corpus.md §5.K.207 R-loan-closure-repointed-first-closure ❌ R-Loan: a closure whose body begins with another one writes through a pointer that was made to lead elsewhere since
// The body that runs again is told from the one it begins with, whose literal is made after the same row. (decision 16711).
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
struct T: forget { x: Int }
struct S: forget { f: T }
fn get(w: &mut S) -> &mut T { &mut w.f }
fn ap(f: fn() -> Int) -> Int { f() }
fn main() -> Int {
    let b = S { f: T { x: 2 } };
    let a = T { x: 1 };
    let r = &mut a;
    let f = || -> Int { || -> Unit {}; let s = &b.f.x; r.x = 5; *s };
    r = get(&mut b);
    ap(f)
}
