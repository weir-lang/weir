// corpus.md §5.K.4 R-limit-meet ❌ R-Residual A function's limit `loose + nodiv` is the meet of its terms: a looping body inside `loose` is outside it

// R-limit-meet-swapped writes the terms the other way round with the same verdict, so the limit is neither the first term nor the last.
//~ ERROR R-Residual @8
limit nodiv = ground { halt };
limit loose = ground { halt, diverge };
fn g() -> Int within loose + nodiv {
    loop { }
}
fn main() -> Int { 0 }
