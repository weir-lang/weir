// corpus.md §5.K.5 R-borrow-assign-origin ❌ R-Escape

// `b = &inner` replaces `b`'s origin with `inner`, which ends with the block (borrow-liveness monitor).
//~ ERROR R-Escape @9
//~ UNCHECKED violation borrow-liveness
fn main() -> Int {
    let outer = 0;
    let b = &outer;
    { let inner = 1; b = &inner; };
    *b
}
//| let outer = 0; let b = &outer; { let inner = 1; b = &inner; }; *b
