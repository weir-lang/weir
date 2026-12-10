// corpus.md §5.U R-return-pending-arg ❌ R-Linear
//~ ERROR R-Linear @10
//~ UNCHECKED violation linear

// `l` is moved into the first argument of `take`; the second argument is `return 0`, which abandons the pending linear argument in `K::Args` without consuming it (R-Linear).
struct L: linear { x: Int }
fn take(l: L, n: Int) -> Int { discard l; n }
fn main() -> Int {
    let l = L { x: 1 };
    take(l, return 0)
}
