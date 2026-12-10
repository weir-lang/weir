// corpus.md §5.M.1 R-decl-names ❌ W-Name

// Declarations name what exists, once: duplicate op, alias of an unknown effect, unknown alias limit,
// handler of an unknown effect, clause for an op the effect lacks, duplicate item, built-in name.
//~ ERROR W-Name @12
//~ ERROR W-Name @13
//~ ERROR W-Name @15
//~ ERROR W-Name @16
//~ ERROR W-Name @17
//~ ERROR W-Name @18
//~ ERROR W-Name @19
effect E { tail op a() -> Int; tail op a() -> Int; }
limit rt = names only {Zork} ground {};
effect Get { tail op get() -> Int; }
handler H for Get { tail get() { 1 } tail put() { 2 } }
handler Z for Zork { tail a() { 1 } }
fn f() -> Int within nope { 1 }
fn f() -> Int { 2 }
fn rc() -> Unit { () }
fn main() -> Int { with g = H { g.get() } +% f() +% with z = Z { 1 } }
