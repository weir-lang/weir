// corpus.md §5.K.14 R-loop-borrow-first-local ❌ R-Escape

// An outer borrow of the loop body's first local escapes the body; the loop's back edge does not carry inner origins. (kills `src/check/expr.rs:710:49: replace < with <= in Checker<'p>::check_loop`)
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness
fn main() -> Int {
    let y = 0;
    let r = &y;
    loop {
        let a = *r;
        r = &a;
    }
}
//| fn main() -> Int {
//|     let y = 0;
//|     let r = &y;
//|     loop {
//|         let a = *r;
//|         r = &a;
//|     }
//| }
