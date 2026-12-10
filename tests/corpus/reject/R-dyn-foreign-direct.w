// corpus.md §5.W.18 R-dyn-foreign-direct ❌ R-Dyn: R-dyn-foreign with the box called directly, no limited function around the call
// A `dyn` box's body is held to its type's row, the effects of its capability parameters and `diverge` (R-Dyn clause 2), wherever it is called: each call is an extent within that row (decision 7112). Unchecked, `effect-row` fires where the extern call runs inside the box.
//~ ERROR R-Dyn @7
//~ UNCHECKED violation effect-row
extern "C" fn grab_c(a: Int) -> Int { a }
fn main[al: Alloc, fr: Free]() -> Int {
    let f = dyn[al] |x: Int| -> Int { grab_c(x) };
    let v = f(1);
    destroy f;
    v
}
