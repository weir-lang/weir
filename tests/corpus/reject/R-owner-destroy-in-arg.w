// corpus.md §5.K.7 R-owner-destroy-in-arg ❌ R-Owner

// `alloc_ref(a, { destroy a; 5 })`: the value operand destroys `a` before the allocation (object-liveness monitor).
//~ ERROR R-Owner @8
//~ UNCHECKED violation object-liveness
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = alloc_ref(a, { destroy a; 5 });
    *p
}
