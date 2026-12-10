// corpus.md §5.K.17 R-answer-destroy-one-branch ❌ R-Bound

// As A-answer-destroy-quiet, with `if coin() { destroy r } else { () }`: under `destruct` the other branch leaks `r` (W-ExplicitDrop), so inference takes `forget`, which `D` does not satisfy (R-Bound at the body). (kills `Index::needs_drop_in`'s `Ty::Answer` arm, which made a `destruct` `R` need no destruction) The clause destroys the `with`'s value on one branch only, so `destruct` is not enough (the other branch leaks it, W-ExplicitDrop): the answer bound is `forget`, and `D`'s glue needs destruction (R-Bound at the body).
//~ ERROR R-Bound @8
struct D: destruct {} drop { event("drop") }
effect P { once op a() -> Unit; }
handler Full[f: Fatal, al: Alloc] for P { once a() cont k { let r = resume k(()); if coin() { destroy r } else { () }; f.fatal("done") } }
fn main[f: Fatal, al: Alloc]() -> Unit { let d = with h = Full[f, al] { h.a(); D {} }; destroy d }
