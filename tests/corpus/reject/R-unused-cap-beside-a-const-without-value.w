// corpus.md §5.K.207 R-unused-cap-beside-a-const-without-value ❌ R-Comptime, R-UnusedCap: `K` has no value, so `f`, which reads it, is not judged and its unused `t` goes unsaid; `g`'s is said
// R-Comptime clause 2: nothing is reported of what reaches such a `const`.
//~ ERROR R-Comptime @7
//~ ERROR R-UnusedCap @9
//~ UNCHECKED outcome
fn d[p: Panic](x: Int) -> Int { div[p](x, 0) }
const K: Int = d[Panic](1);
fn f[t: Throw]() -> Int { K }
fn g[t: Throw]() -> Int { 1 }
fn main() -> Int { 0 }
