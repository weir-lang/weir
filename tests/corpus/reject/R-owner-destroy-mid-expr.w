// corpus.md §5.K.7 R-owner-destroy-mid-expr ❌ R-Escape

// `*p + { destroy a; *q }` (region-liveness monitor).
//~ ERROR R-Escape @10
//~ UNCHECKED violation region-liveness
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = alloc_ref(a, 5);
    let q = alloc_ref(a, 6);
    *p +% { destroy a; *q }
}
