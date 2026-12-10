// corpus.md §5.O.2 A-forget-copy-guard-store-outer ✅ A guard stores a borrow of a forgotten copy local that outlives the `with`

// `forget x` keeps `x` (decision 124); `x` is declared before the `with`, so the store outlives nothing (decision 276). Value 5.
//~ OUTCOME value 5
effect Ask { fallible op ask() -> Int; }
handler H for Ask { fallible ask() { abort(0) } }
fn main() -> Int {
    let y = 0;
    let x = 5;
    let o = &y;
    forget x;
    let v = with a = H { a.ask() on_abort { o = &x } };
    *o +% v
}
