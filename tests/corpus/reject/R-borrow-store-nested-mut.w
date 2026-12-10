// corpus.md §5.K.7 R-borrow-store-nested-mut ❌ R-Escape

// `w.m.r = &inner` stores into `s` through the `&mut S` held in `w` (borrow-liveness monitor). The store lands in `s` through the `&mut` held in `w.m`; `s` gains `inner`.
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
struct W: forget { m: &mut S }
fn main() -> Int {
    let outer = 0;
    let s = S { r: &outer };
    { let inner = 1; let w = W { m: &mut s }; w.m.r = &inner; () };
    *s.r
}
//| { let inner = 1; let w = W { m: &mut s }; w.m.r = &inner; () };
