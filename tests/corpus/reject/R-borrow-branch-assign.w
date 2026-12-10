// corpus.md §5.K.6 R-borrow-branch-assign ❌ R-Escape

// Origins join at the `if`: `b` may borrow `inner` (borrow-liveness monitor). Origins join at the `if`: `b` may borrow `inner`, which ends with the block.
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness
fn main() -> Int {
    let outer = 0;
    let b = &outer;
    {
        let inner = 1;
        if true { b = &inner; } else { b = &outer; };
    };
    *b
}
//| { let inner = 1; if true { b = &inner; } else { b = &outer; }; };
//| *b
