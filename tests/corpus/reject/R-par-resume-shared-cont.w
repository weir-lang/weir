// corpus.md §5.K.18 R-par-resume-shared-cont ❌ R-Linear, R-Par

// Decision 282: both branches of a `strict` handler's `par` resume the clause's continuation `k`, declared outside them (object-liveness monitor). R-Linear: `k` is then never consumed.
//~ ERROR R-Linear @8
//~ ERROR R-Par @8
//~ UNCHECKED violation object-liveness
effect Act { once op op() -> Unit; }
handler H[th: Threads, al: Alloc] for Act shared strict cross { once op() cont k { par[th] i in 0..2 { resume k(()) } } }
fn main[th: Threads, al: Alloc]() -> Unit { with c = H[th, al] { c.op() } }
