// corpus.md §5.P.3 R-pub-raise-lends-borrow ❌ R-Bound

// A-pub-raise-callback-supply with an op whose argument is a borrow: `fail(r: &Int)` is `raise`, but a handler may implement it `terminal` and move the task while its clause holds `r`'s referent, so the callback's capability, which may, still misses `pub fn check`'s `any` (decision 5156).
//~ ERROR R-Bound @9
effect Fail { raise op fail(r: &Int) -> !; }
handler F for Fail shared { raise fail(r: &Int) { 100 } }
pub fn check[f: Fail](x: &Int) -> Int { if *x == 7 { f.fail(x) } else { *x } }
fn run(g: fn[f: Fail portable]() -> Int) -> Int { with h = F { g[h]() } }
fn main() -> Int { let n = 7; run(fn[f: Fail portable] || -> Int { check[f](&n) }) }
