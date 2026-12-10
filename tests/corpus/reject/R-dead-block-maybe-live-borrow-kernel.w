// corpus.md §5.K.68 R-dead-block-maybe-live-borrow-kernel ❌ R-Escape: the block throws on one branch only, so its path may reach its end with `&u`, a borrow of its own `let`
// The live neighbour of A-dead-block-local-borrow-kernel: a path that may be live at the block's end yields its tail's origins (R-Escape clause 12, decision 786).
//~ ERROR R-Escape @6
//~ UNCHECKED violation borrow-liveness
fn main[t: Throw]() -> Int {
    let r = { if coin() { t.throw("m") } else { () }; let u = 5; &u };
    *r
}
