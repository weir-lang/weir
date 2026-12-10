// corpus.md §5.T R-take-apart-drop-glue ❌ W-Move: a struct that declares `drop` is not taken apart, since its glue must run on the whole value (W-Move clause 3, as Rust's E0509)
// Unchecked, the interpreter refuses the `match` as ill-formed: nothing would run `G`'s glue.
//~ ERROR W-Move @8
//~ UNCHECKED ill-formed
struct G: destruct { n: Int, m: Int } drop { event("drop") }
fn main() -> Int {
    let g = G { n: 1, m: 2 };
    match g { G(n, m) => n +% m }
}
