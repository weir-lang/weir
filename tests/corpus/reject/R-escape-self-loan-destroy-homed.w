// corpus.md §5.S.2 R-escape-self-loan-destroy-homed ❌ R-Escape: R-escape-self-loan-destroy-kernel in a homed holder `S[heap]`, the self-loan stored through `&mut s`: `destroy s` moves it into glue reading `*self.b` (decisions 12631, 13541)
// A homed struct runs its type's drop glue as an unhomed one does, so its release sees the borrow (R-Loan clause 1) and the self-loan is R-Escape clause 4's. Unchecked, object-liveness reports the read.
//~ ERROR R-Escape @12
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
struct S: destruct { a: Int, b: &Int, h: Box[home] P } drop { event("glue"); let _k = *self.b; () }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 0;
    let s: S[heap] = S { a: 1, b: &z, h: new[al] P { x: 1 } };
    let r = &mut s;
    (*r).b = &(*r).a;
    destroy s;
    1
}
