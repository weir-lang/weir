// corpus.md §5.U R-break-pending-box ❌ W-ExplicitDrop
//~ ERROR W-ExplicitDrop @10
//~ UNCHECKED violation explicit-drop

// `new[alloc] N { x: 1 }` is evaluated as the first argument of `take`; the second argument `break 0` abandons the pending `Box` in `K::Args` without `destroy` (W-ExplicitDrop).
struct N: forget { x: Int }
fn take[fr: Free](b: Box[_] N, y: Int) -> Int { destroy b; y }
fn main[alloc: Alloc, fr: Free]() -> Int {
    loop {
        take[fr](new[alloc] N { x: 1 }, break 0)
    }
}
