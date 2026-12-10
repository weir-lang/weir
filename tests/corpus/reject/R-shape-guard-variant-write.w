// corpus.md §5.T R-shape-guard-variant-write ❌ R-Loan

// A guard that replaces a variant ends the payload borrows into it on the abort paths that run it, as the same write does anywhere else (R-ShapeStable): `p` survives the `Catch` and read `Empty`'s payload (decision 306).
//~ ERROR R-Loan @12
//~ UNCHECKED violation shape
struct N: forget { x: Int }
enum E: forget { Full(N), Empty }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main() -> Int {
    let e = Full(N { x: 1 });
    match &mut e {
        Full(p) => { with c = Catch { c.throw("x") on_abort { e = Empty; } }; p.x },
        Empty => 0,
    }
}
