// corpus.md §5.K.155 A-loan-replace-result-repoints ✅ value 1: what `replace` hands back is held neither in the place it left nor by the `&mut` it was taken through, so `q = o` on one path leaves `q` where `o` or `q` pointed (R-Escape clause 1; decision 16262)
//~ OUTCOME value 1
struct W: forget { x: Int }
fn flip() -> Bool { true }
fn main() -> Int { let u = 1; let c = 2; let w = 3;
  let p = &mut u; let q = &mut c;
  if flip() { let o = replace(&mut p, &mut *q); q = o; } else { () };
  let s = &*q; w = 5; *s }
