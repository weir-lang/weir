// corpus.md §5.G R-loop-comes-round ❌ R-Residual: a `loop` may come round, and performs `diverge`, where a branch of its body's last expression goes on to the end, and where a `continue` is of it, by its label from a loop inside too (R-NoAmbient clause 4)

//~ ERROR R-Residual @8
//~ ERROR R-Residual @16
//~ ERROR R-Residual @20
//~ ERROR R-Residual @28
fn falls(n: Int) -> Int within realtime {
    loop 'a {
        if n > 3 { break 'a 1 } else { () }
    }
}

fn next(n: &mut Int) -> Bool within realtime { *n = *n +% 1; *n < 3 }

fn again(n: &mut Int) -> Int within realtime {
    loop { if next(n) { continue } else { break 2 } }
}

fn outer(n: &mut Int) -> Int within realtime {
    loop 'a {
        for i in 0usize..3usize { if next(n) { continue 'a } else { () } };
        break 'a 3
    }
}

fn after(n: Int) -> Int within realtime {
    let k = 0;
    loop 'a {
        loop { if n > 3 { break 'a 1 } else { break } };
        k = k +% 1
    }
}

fn main() -> Int { let n = 0; falls(4) +% again(&mut n) +% outer(&mut n) +% after(4) }
