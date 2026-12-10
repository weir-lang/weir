// corpus.md §5.K.196 R-mut-gate-canon-handler-fields ❌ R-Canon: canonical handler `Hs` has a field `n` and no attributes: an installation supplies no field (R-Canon clause 2)
// (kills `src/check/reflect.rs:1180:56: replace || with && in Checker<'p>::check_canon_decl`, as of 84896eb4, under which fields or a `finally` were refused only beside attributes and the declaration was accepted)
//~ ERROR R-Canon @7
effect G<Self_> { tail op get(__self: &mut Self_) -> Int row {}; }
struct S: destruct {}
handler Hs(n: Int) for G<S> { tail get(__self: &mut S) { self.n } }
canon G<S> = Hs;
fn main() -> Int { 0 }
