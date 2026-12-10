// corpus.md §5.L.3 R-loop-reinit-linear ❌ R-Linear

// As R-loop-reinit-box with a linear value consumed by `discard` before the loop (linear monitor). `v` is consumed before the loop and assigned inside it: the second iteration overwrites a linear value that was never consumed.
//~ ERROR R-Linear @10
//~ UNCHECKED violation linear
struct Tok: linear { n: Int }
fn main() -> Int {
    let v = Tok { n: 0 };
    discard v;
    loop {
        v = Tok { n: 1 };
    }
}
//| let v = Tok { n: 0 }; discard v;
//| loop { v = Tok { n: 1 }; }
