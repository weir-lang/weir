// corpus.md §5.G R-dyn-callee-captured ❌ R-Loan: R-Dyn clause 10, the closure an argument calls replaces the box it captured, a field of a struct, which the call goes through a borrow of
//~ ERROR R-Loan @9
//~ UNCHECKED violation object-liveness
struct F: destruct { g: Box[heap] dyn fn(Int) -> Int }
fn main[al: Alloc, f: Free]() -> Int {
    let s = F { g: dyn[al] |x: Int| -> Int { x +% 10 } };
    let r = &s.g;
    let renew = || -> Int { let o = replace(&mut s.g, dyn[al] |x: Int| -> Int { x +% 20 }); destroy o; 1 };
    let v = r(renew());
    destroy s;
    v
}
