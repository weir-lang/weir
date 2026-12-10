// corpus.md §5.K.68 A-glue-free-from-alloc-kernel ✅ R-DropRow: drop glue taking a `Free` is given, at the `destroy`, the root's `Alloc`, which includes `Free`
// The capability a glue parameter takes at a `destroy` is the innermost one whose effect is or includes the parameter's (`effect Alloc : Free`, W-Cap clauses 7–8). `KW.check` and the model's machine matched the effect exactly, so the model reported R-DropRow and its run an ambient violation where weir accepts and runs the glue (`includesEffect`, decision 785). Trace `drop`.
//~ OUTCOME value 0
//~ TRACE drop
struct S: destruct {} drop[f: Free] { event("drop") }
fn main[al: Alloc]() -> Int {
    let s = S {};
    destroy s;
    0
}
