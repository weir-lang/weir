// corpus.md §5.K.5 R-owner-dead-alloc ❌ R-Owner

// A destroyed owner supplies no `alloc_ref` evidence (object-liveness monitor).
//~ ERROR R-Owner @10
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    destroy a;
    let l = alloc_ref(a, P { x: 1 });
    l.x
}
//| destroy a; let l = alloc_ref(a, P { x: 1 })
