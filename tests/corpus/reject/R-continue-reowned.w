// corpus.md §5.U R-continue-reowned ❌ R-Linear
//~ ERROR R-Linear @10
//~ UNCHECKED violation linear

// `v` is consumed before the loop, re-assigned in the body, and `continue` jumps to the loop head with `v` owned again: `loop_head_owned` rejects the re-owned linear local (R-Linear).
struct Tok: linear { n: Int }
fn main() -> Int {
    let v = Tok { n: 0 };
    discard v;
    loop {
        v = Tok { n: 1 };
        continue
    }
}
