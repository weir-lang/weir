// corpus.md §5.S.2 R-loan-received-clause-stand-in-stored ❌ R-Loan: a clause stores in `(*x).b` a borrow of what `(*x).a` points to, a stand-in below its `&mut` parameter's referent; the perform site then writes through `s.a` and reads `s.b` (hole, decision 7148)
// The clause's exit judged only the referent, where a function's judges every stand-in below it, so the loan of `*(*x).a` left in `*x` went unseen at the perform site. Unchecked, frozen-referent reports the read of `s.b`. Since decision 16910 the store itself is refused (R-Loan clause 32).
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
struct S3: forget { a: &mut Int, b: &Int }
effect Poke { tail op poke(x: &mut S3) -> Int; }
handler HP for Poke {
    tail poke(x: &mut S3) {
        (*x).b = &*(*x).a;
        0
    }
}
fn main() -> Int {
    let n = 1;
    let m = 2;
    let s = S3 { a: &mut n, b: &m };
    let v = with c = HP { c.poke(&mut s) };
    *s.a = 7;
    let w = *s.b;
    v +% w
}
