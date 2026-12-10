// corpus.md §5.S.2 R-frozen-reborrow-copy-after-write ❌ R-Loan: `w = v`, a copy of `v = &h` made after `*h.r = 22`, then `*(*w).r`; a copy is the same borrow
// The neighbour of R-frozen-reborrow-array-ref-after-write by copy: a copy of a `Value::Ref` carries its `Access`, so it is the same borrow, seen before decision 9350 and still (in Kernel W's semantics too: `copyV` keeps a shared reference's stamp); `let w = &*v;` in its place is frozen-referent only since decision 9350 (spikes/r9200-monreborrow/cases/R-frozen-reborrow-after-write.w).
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct S1: forget { r: &mut Int }
fn main() -> Int {
    let n = 1;
    let h = S1 { r: &mut n };
    let v = &h;
    *h.r = 22;
    let w = v;
    *(*w).r
}
