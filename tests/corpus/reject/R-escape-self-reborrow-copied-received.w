// corpus.md §5.S.2 R-escape-self-reborrow-copied-received ❌ R-Escape, R-Loan: R-escape-self-reborrow-copied in an `s` the code received, whose `&mut` no loan here stands for, handed on whole to code that writes through `s.w` and reads `*s.p` (decision 16733)
//~ ERROR R-Escape @11
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct Pt: forget copy { x: Int, y: Int }
struct S: forget { p: &Int, w: &mut Pt }
fn take(v: S) -> Int { (*v.w).x = 5; *v.p }
fn pass(s: S) -> Int {
    let c = s.w;
    s.p = &c.x;
    take(s)
}
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let z = 0;
    pass(S { p: &z, w: &mut o })
}
