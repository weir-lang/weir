// corpus.md §5.K.14 R-store-site-other-holder ❌ R-Escape

// A whole-value store into `r` keeps where `q` gained its borrow: the escape of `a` through `q` is reported at that store. (kills `src/check/flow.rs:220:47: replace != with == in Flow::record_stores`)
//~ ERROR R-Escape @12
//~ UNCHECKED violation borrow-liveness
fn main() -> Int {
    let y = 0;
    let q = &y;
    let r = &y;
    {
        let a = 1;
        q = &a;
        r = &y;
        ()
    };
    *q +% *r
}
//| fn main() -> Int {
//|     let y = 0;
//|     let q = &y;
//|     let r = &y;
//|     {
//|         let a = 1;
//|         q = &a;
//|         r = &y;
//|         ()
//|     };
//|     *q + *r
//| }
