// corpus.md §5.U R-break-join-disagree ❌ R-Linear
//~ ERROR R-Linear @10
//~ UNCHECKED violation linear

// Two `break` paths target the same loop, one consuming `l` and one leaving it owned: `merge` at the loop exit rejects the disagreement (R-Linear).
struct L: linear { x: Int }
fn main() -> Int {
    let l = L { x: 1 };
    loop {
        if coin() {
            discard l;
            break 1
        } else {
            break 2
        }
    }
}
