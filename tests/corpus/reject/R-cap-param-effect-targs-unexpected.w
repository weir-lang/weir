// corpus.md §5.K.33 R-cap-param-effect-targs-unexpected ❌ W-TypeArity, R-UnusedCap: a capability parameter gives type arguments to an effect that declares none
// (kills `src/check/driver.rs:842:16: delete ! in Checker<'p>::check_cap_params_wf`, `src/check/driver.rs:842:46: replace && with || in Checker<'p>::check_cap_params_wf`) `Lg` has no type parameters and `l: Lg<Int>` gives one: the arity is checked whenever either list is non-empty, here the arguments alone. Static only.
//~ ERROR R-UnusedCap @6
//~ ERROR W-TypeArity @6
effect Lg { tail op log(m: Str) -> Unit; }
fn f[l: Lg<Int>]() -> Unit { () }
fn main() -> Unit { () }
