// corpus.md §5.D A-box-value-int ✅ `new[c] (e)` boxes the value of any expression: an `Int` read back through `*b`, a box boxed again and read through `**bb` (value 42)

// `new[c] (e)` is `new` of a value rather than a literal: its type is `Box[region(c)] τ` for `e: τ`, here `Box[_] Int` and `Box[_] Box[_] Int`. `*b` copies the `Int` out; `destroy b` frees the box, and `destroy bb` the outer box after the inner one.
//~ OUTCOME value 42
fn main[al: Alloc, fr: Free]() -> Int {
    let b = new[al] (40);
    let x = *b;
    destroy b;
    let bb = new[al] (new[al] (2));
    let y = **bb;
    destroy bb;
    x +% y
}
//| let b = Box::new(40); let x = *b; let bb = Box::new(Box::new(2)); x + **bb
