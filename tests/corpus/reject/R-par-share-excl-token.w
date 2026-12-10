// corpus.md §5.K.18 R-par-share-excl-token ❌ R-Par

// The branches of `par` share `x`, an exclusive `X`'s token (migration monitor). (executor mutation pass; kills `check_par`'s non-portable-token guard → `false` and `!=` → `==`) The branches of `par` share `x`, the token of the exclusive `X` (R-Par via R-ShareCap).
//~ ERROR R-Par @11
//~ UNCHECKED violation migration
effect E { tail op get() -> Int; }
effect T { tail op tick() -> Unit; }
handler X(tag: Int) for T { tail tick() { () } }
handler C[th: Threads] for E shared cross {
    tail get() { 0 }
    finally { with x = X(0) { par[th] i in 0..2 { x.tick() } } }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.get() } }
