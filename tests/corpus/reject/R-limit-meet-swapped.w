// corpus.md §5.K.4 R-limit-meet-swapped ❌ R-Residual R-limit-meet with the terms swapped: `nodiv + loose` is the same meet, and the looping body is outside it

// With `loose` alone the body fits (R-limit-meet's comment).
//~ ERROR R-Residual @8
limit nodiv = ground { halt };
limit loose = ground { halt, diverge };
fn g() -> Int within nodiv + loose {
    loop { }
}
fn main() -> Int { 0 }
