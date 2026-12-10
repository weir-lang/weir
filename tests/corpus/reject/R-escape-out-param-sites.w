// corpus.md §5.K.14 R-escape-out-param-sites ❌ R-Escape, R-Store

// An inner block reports its first escaping store through an `&mut` parameter and the exit check the rest; the body block leaves its stores to the exit check, one per parameter (borrow-liveness monitor). (kills `src/check/block.rs:218:33: replace match guard *body == b.id with true in Checker<'p>::check_block_inner`; `src/check/block.rs:218:33: replace match guard *body == b.id with false in Checker<'p>::check_block_inner`; `src/check/block.rs:218:39: replace == with != in Checker<'p>::check_block_inner`; `src/check/block.rs:250:26: replace == with != in Checker<'p>::check_block_inner`)
//~ ERROR R-Escape @13
//~ ERROR R-Store @15
//~ ERROR R-Store @23
//~ UNCHECKED violation borrow-liveness
fn inner(out: &mut &Int, c: Bool) -> Unit {
    {
        let x1 = 1;
        let x2 = 2;
        if c {
            *out = &x1
        } else {
            *out = &x2
        }
    }
}
fn body(out: &mut &Int, c: Bool) -> Unit {
    let y1 = 1;
    let y2 = 2;
    if c {
        *out = &y1
    } else {
        *out = &y2
    }
}
fn main() -> Int {
    let z = 0;
    let p = &z;
    inner(&mut p, true);
    body(&mut p, false);
    *p
}
//| fn inner(out: &mut &Int, c: Bool) -> Unit {
//|     {
//|         let x1 = 1;
//|         let x2 = 2;
//|         if c {
//|             *out = &x1
//|         } else {
//|             *out = &x2
//|         }
//|     }
//| }
//| fn body(out: &mut &Int, c: Bool) -> Unit {
//|     let y1 = 1;
//|     let y2 = 2;
//|     if c {
//|         *out = &y1
//|     } else {
//|         *out = &y2
//|     }
//| }
//| fn main() -> Int {
//|     let z = 0;
//|     let p = &z;
//|     inner(&mut p, true);
//|     body(&mut p, false);
//|     *p
//| }
