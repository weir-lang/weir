// corpus.md §5.L.6 A-sharecap-stateless-par ✅ R-ShareCap: R-par-share-excl-token with its handler stateless: the token of a handler with no fields is portable, so `par` branches may share it (R-Par) (decision 6125)
// R-par-share-excl-token's program before decision 6125, whose rejection rested on the exclusive receiver alone: the handler declares no fields, so R-ShareCap clause 1 judges its token as a `shared` one's, and the run time enters it with no receiver loan or creating thread. R-par-share-excl-token keeps the rejection with a field.
//~ OUTCOME value 0

effect E { tail op get() -> Int; }
effect T { tail op tick() -> Unit; }
handler X for T { tail tick() { () } }
handler C[th: Threads] for E shared cross {
    tail get() { 0 }
    finally { with x = X { par[th] i in 0..2 { x.tick() } } }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.get() } }
