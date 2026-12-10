// corpus.md §5.L.4 R-origin-read-through-alias ❌ R-Loan

// `y` is read through `p` after `s` was re-pointed at `x`; a later update of `s` must not hide that `y` borrows `x` (object-liveness monitor).
//~ ERROR R-Loan @14
//~ UNCHECKED violation object-liveness
struct B: forget { v: Int }
struct S: forget { r: &Int }
fn main[a: Alloc, f: Free]() -> Int {
    let z = new[a] B { v: 2 };
    let x = new[a] B { v: 1 };
    let s = S { r: &z.v };
    let p = &s;
    s = S { r: &x.v };
    let y = p.r;
    s = S { r: &z.v };
    destroy x;
    let n = *y;
    destroy z;
    n
}
//| let s = S { r: &z.v }; let p = &s; s = S { r: &x.v }; let y = p.r; s = S { r: &z.v }; destroy x; let n = *y;
