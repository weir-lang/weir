// corpus.md §5.K.40 R-const-twice-cyclic-shadowed ❌ W-Name, W-Const: of two `const C`, the one the name does not resolve to reads `C`, so its initialiser needs its own value
// `C`'s edges lead to the first declaration, which names `C`: a cycle (W-Const clause 2), found by that `const`'s own reach (`ConstGraph::deps`), not by the one-pass component test that serves the `const` the name's table holds, the second (decision 568). (kills `src/check/consts.rs:159:9: replace ConstGraph<'p>::deps -> BTreeSet<&'p str> with BTreeSet::new()`, `… with BTreeSet::from_iter([""])`, `… with BTreeSet::from_iter(["xyzzy"])`, `src/check/consts.rs:185:25: replace match guard std::ptr::eq(d, c) with true in ConstGraph<'p>::cyclic`)
//~ ERROR W-Const @5
//~ ERROR W-Name @6
const C: Int = C +% 1;
const C: Int = 1;
fn main() -> Int { 0 }
