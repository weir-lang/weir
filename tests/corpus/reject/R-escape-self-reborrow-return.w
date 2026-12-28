// corpus.md §5.S.2 R-escape-self-reborrow-return ❌ R-Loan: `make` stores into `s.p` a borrow taken through `s.w` and returns `s`, which `main` then writes through `s.w` and reads through `s.p` (decision 13430)
// `s` depends on itself (R-Escape clause 4), so the value leaving `make` reaches `s`, which ends there (R-Escape clause 10); the caller would see the two parts as unrelated borrows of `o`. Rust refuses the move (E0505). Unchecked, frozen-referent reports the read. Since decision 16910 the store itself is refused (R-Loan clause 32).
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
struct Pt: forget copy { x: Int, y: Int }
struct S: forget { p: &Int, w: &mut Pt }
fn make(w: &mut Pt, z: &Int) -> S {
    let s = S { p: z, w: w };
    s.p = &(*s.w).x;
    s
}
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let z = 0;
    let s = make(&mut o, &z);
    (*s.w).x = 5;
    *s.p
}
