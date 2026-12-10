// corpus.md §5.K.203 R-unused-cap-param-arg-not-trait ❌ R-UnusedCap: a capability whose effect argument names the function's type parameter is still unused when its effect is no trait
// (kills `src/check/unused.rs:161:17: replace && with || in Checker<'p>::needed`; decision 6320) Only a trait bound's capability, a trait effect instantiated at the unit's type parameter, is needed by the signature (R-Canon clause 5); `Cell<T>` is an ordinary effect, so `f`'s `c` is unused. The mutant took any capability whose first argument mentions a type parameter for a trait bound, and accepted this. Static only.
//~ ERROR R-UnusedCap @6
// --- shared setup ---
effect Cell<T> { tail op get() -> T; }
fn f<T>[c: Cell<T>]() -> Int { 1 }
handler C for Cell<Int> { tail get() { 1 } }
fn main() -> Int { with c = C { f<Int>[c]() } }
