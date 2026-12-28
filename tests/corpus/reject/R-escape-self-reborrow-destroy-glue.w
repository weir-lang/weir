// corpus.md §5.S.2 R-escape-self-reborrow-destroy-glue ❌ R-Loan: `s.p = &(*s.w).x` then `destroy s`, whose glue writes `*self.w` and reads `*self.p`, inside Kernel W (decisions 13430, 12631)
// The pair depends on `s` itself through `s.w`, so `destroy s` moves it into glue that writes the place `p` borrows and then reads it. Unchecked, frozen-referent reports the read. Since decision 16910 the store itself is refused (R-Loan clause 32).
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct Pt: destruct { x: Int, y: Int }
struct S: destruct { p: &Int, w: &mut Pt } drop { (*self.w).x = 5; event("glue"); let k = *self.p; () }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let z = 0;
    let s = S { p: &z, w: &mut o };
    s.p = &(*s.w).x;
    destroy s;
    1
}
