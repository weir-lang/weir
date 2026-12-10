// corpus.md §5.K.68 A-dead-block-local-borrow-kernel ✅ R-Escape: a block throws, then borrows its own `let` `u` as its tail: the path is dead at the block's end, so no borrow of `u` leaves it
// A block whose path is dead at its end yields `!` and borrows nothing (R-Escape clause 12). Weir and `KW.check` both reported `&u` escaping; `weir kernel` now exports every tail as `(); e`, so the model judges a `let`'s last scope end as weir does (decision 786).
//~ OUTCOME unwind "m"
fn main[t: Throw]() -> Int {
    let r = { t.throw("m"); let u = 5; &u };
    *r
}
