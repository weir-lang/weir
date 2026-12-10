// corpus.md §5.K.114 A-glue-free-from-alloc-nested ✅ R-DropRow: A-glue-free-from-alloc-kernel with the struct's field and a boxed value of the field's type also needing a `Free`, which the root's `Alloc` serves at each `destroy`
// Natively a glue's `Free` parameter that names no region takes the innermost capability that is or includes a `Free`, as the checker and interpreter resolve it, and so does the field's glue the struct's runs (decision 882). Trace `drop, in, in`.
//~ OUTCOME value 0
//~ TRACE drop, in, in
struct In: destruct {} drop[f: Free] { event("in") }
struct S: destruct { i: In } drop[f: Free] { event("drop") }
fn main[al: Alloc]() -> Int {
    let s = S { i: In {} };
    destroy s;
    let b = new[al] In {};
    destroy b;
    0
}
