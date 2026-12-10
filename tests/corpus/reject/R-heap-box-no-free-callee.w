// corpus.md §5.D.1 R-heap-box-no-free-callee ❌ R-DropRow
// Outside `main`, `heap` is reachable only through a capability parameter serving `heap`: destroying `Box[heap] N` in a callee with only `f: Free` (serving `_`) is rejected (R-DropRow; ambient monitor when `_` is instantiated to another region).
//~ ERROR R-DropRow @8
//~ UNCHECKED violation ambient
struct N: forget { x: Int }
fn kill[f: Free](x: Box[_] N, b: Box[heap] N) -> Unit {
    destroy x;
    destroy b
}
fn main[al: Alloc]() -> Unit {
    let a = arena[al]();
    let x = with a { new[a.alloc] N { x: 1 } };
    let b = new[al] N { x: 2 };
    kill[a.free](x, b)
}
