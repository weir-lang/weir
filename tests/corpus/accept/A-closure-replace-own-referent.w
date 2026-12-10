// corpus.md §5.K.62 A-closure-replace-own-referent ✅ W-ClosureBorrow: a closure replaces captured `r` with `&b`; an `Int` local `w` it may have been re-pointed to dies before `*r` is read
// Inside the closure `r` may point at every owned `Int` capture (W-ClosureBorrow clause 6), `w` among them, and `replace(&mut r, &b)`'s write-back hands `r` what `r` points at. Only `r` itself hands those, so storing them there again stores nothing new: the summary's store into `r` is `&b` alone, not the re-point targets (`write_back`'s `Again`, decision 724). `r` never points at `w`, and `*r` reads `b` (value 1).
//~ OUTCOME value 1
fn main() -> Int {
    let b = 1;
    let s = 0;
    let r = &s;
    {
        let w = 7;
        let f = || -> Unit { let o = replace(&mut r, &b); forget o; };
        f();
        forget w;
    };
    let v = *r;
    v
}
