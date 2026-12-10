// corpus.md §5.D A-unbox-linear ✅ A linear payload moved out of its box is consumed by its consuming function: the block is freed, the token alive in the frame (value 3)

// `Tok` is linear: it has no destructor, so `destroy b` of a `Box[_] Tok` is R-Linear. `unbox(b)` frees the block and answers the token, which `spend` consumes (R-Linear).
//~ OUTCOME value 3
struct Tok: linear { n: Int }
fn spend(t: Tok) -> Int { match t { Tok(n) => n } }
fn main[al: Alloc, fr: Free]() -> Int {
    let b = new[al] Tok { n: 3 };
    let t = unbox(b);
    spend(t)
}
//| let t = Box::into_inner(Box::new(Tok { n: 3 })); spend(t)
