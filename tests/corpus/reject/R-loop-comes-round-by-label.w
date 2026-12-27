// corpus.md §5.G R-loop-comes-round-by-label ❌ R-Residual: a labelled `loop` comes round by a `continue` with no label, and by one with its label from inside a loop of another label (R-NoAmbient clause 4)
//~ ERROR R-Residual @7
//~ ERROR R-Residual @10
fn next(n: &mut Int) -> Bool within realtime { *n = *n +% 1; *n < 3 }

fn again(n: &mut Int) -> Int within realtime {
    loop 'a { if next(n) { continue } else { break 'a 2 } }
}
fn outer(n: &mut Int) -> Int within realtime {
    loop 'a {
        for 'b i in 0usize..3usize { if next(n) { continue 'a } else { () } };
        break 'a 3
    }
}

fn main() -> Int { let n = 0; again(&mut n) +% outer(&mut n) }
