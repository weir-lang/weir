// corpus.md §5.K.4 A-limit-meet ✅ R-Residual A function's limit is any bound expression, its terms met: a body inside both `loose` and `nodiv` fits `loose + nodiv`

// R-limit-meet and R-limit-meet-swapped are a body inside `loose` only, refused in either order of the terms.
limit nodiv = ground { halt };
limit loose = ground { halt, diverge };
fn g(x: Int) -> Int within loose + nodiv { x +% 1 }
fn main() -> Int { g(1) }
