// corpus.md §5.K.63 A-closure-store-own-value-back ✅ W-ClosureBorrow: a closure stores a copy of captured `r`'s value back into `r` (`let t = r; replace(&mut r, t)`); an `Int` local `w` it may have been re-pointed to dies before `*r` is read
// Inside the closure `r` may point at every owned `Int` capture (W-ClosureBorrow clause 6), `w` among them, so `t` borrows all of them, and the summary recorded each as stored into `r`: the call handed `r` a borrow of `w`, R-Escape at the block's end (found by `tests/metamorphic.rs` dead lets on decision 720's first R-closure-store-abort-path; decision 724, *Not done*). Those targets stand for the value the enclosing code gives `r` before the call, which the summary names by the capture (`Read`) and each call reads there; a node the body never names is no storage of the summary. `r` never points at `w`, and `*r` reads `s` (value 0).
//~ OUTCOME value 0
fn main() -> Int {
    let b = 1;
    let s = 0;
    let r = &s;
    {
        let w = 7;
        let f = || -> Unit { let t = r; let o = replace(&mut r, t); forget o; };
        f();
        forget w;
    };
    let v = *r;
    forget b;
    v
}
