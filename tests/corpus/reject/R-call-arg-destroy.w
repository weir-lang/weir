// corpus.md §5.K.7 R-call-arg-destroy ❌ R-Escape

// `read(p, { destroy a; () })`: a later argument releases what an earlier one depends on (region-liveness monitor).
//~ ERROR R-Escape @10
//~ UNCHECKED violation region-liveness
fn read(p: Ref[_] Int, u: Unit) -> Int { *p }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = alloc_ref(a, 7);
    read(p, { destroy a; () })
}
