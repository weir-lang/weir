// corpus.md §5.V R-generic-copy-per-instance ❌ W-Move: a `copy` generic struct holding a non-bitcopy argument in a bare field is not bitcopy (R-Kinds clause 5), so `d = c` moves `c` and reading `c` afterwards uses a moved value
// Unchecked, the box is freed through `d` and then read through `c`.
//~ ERROR W-Move @10
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
struct Two<A: linear, B: linear>: forget copy { x: A, y: B }
fn main[al: Alloc, f: Free]() -> Int {
    let c = Two<Box[heap] P, Int> { x: new[al] P { x: 40 }, y: 0 };
    let d = c;
    let n = match d { Two(bx, y) => { destroy[f] bx; y } }; let m = (*c.x).x;
    n +% m
}
//| let d = c; c.0.x
