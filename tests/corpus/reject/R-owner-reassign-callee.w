// corpus.md §5.O.3 R-owner-reassign-callee ❌ W-Type

// As R-owner-reassign-through-mut in a callee, `fn swap(m: &mut Arena) -> Unit { *m = arena() }` called as `swap(&mut a)`. Region-liveness monitor.
//~ ERROR W-Type @7
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn exchange[al: Alloc](m: &mut Arena) -> Unit { *m = arena[al]() }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, P { x: 1 });
    exchange[al](&mut a);
    r.x
}
