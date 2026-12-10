// corpus.md §5.K.45 R-clause-stores-field-borrow ❌ R-Escape: a clause stores what the handler's fields borrow through an `&mut` argument, so the perform hands the argument's referent a borrow of `x`, which dies before it is read
// What a clause stores through an `&mut` parameter may borrow what the fields borrow (`declared_result`'s store part, R-HandOut clause 4, decision 647); the store reaches `s` at the perform.
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
effect Put { tail op put(s: &mut S) -> Unit; }
handler H(r: &Int) for Put { tail put(s: &mut S) { (*s).r = self.r } }
fn main() -> Int {
    let outer = 1;
    let s = S { r: &outer };
    { let x = 2; with h = H(&x) { h.put(&mut s) } };
    *s.r
}
