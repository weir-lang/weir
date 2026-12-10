// corpus.md §5.V R-generic-ty-wf ❌ W-Name, W-TypeArity, R-Kinds, R-TypeBound
// Declaration and type well-formedness for generic items and types: `check_tparams_wf` rejects `copy` combined with `destruct` or non-empty `drops` (R-Kinds) and unknown effects in struct `drops` bounds (W-Name); `check_ty_wf_in` checks every type argument of `Ty::Named` and parameter/return types of `Ty::Fn` for undeclared type parameters (W-Name) and arity (W-TypeArity); `check_type_args` rejects `!` as a type argument (replacing it with `{error}`, which `has_error` suppresses in `Option<{error}>`) and rejects a `fix` argument where the parameter is movable (R-TypeBound).
//~ ERROR R-Kinds @15
//~ ERROR R-Kinds @16
//~ ERROR W-Name @17
//~ ERROR W-Name @18
//~ ERROR W-Name @19
//~ ERROR W-TypeArity @19
//~ ERROR W-Name @20
//~ ERROR W-Name @21
//~ ERROR R-TypeBound @22
//~ ERROR R-TypeBound @24
struct Pin: forget fix { n: Int }
struct Pair<A: copy, B: copy>: forget copy { a: A, b: B }
struct BadCopyDestr<T: copy destruct>: forget { x: Int }
fn bad_copy_drops<T: copy drops {f}>[f: Free]() -> Unit { () }
fn bad_drops_eff<T: drops {nosuch}>() -> Unit { () }
fn bad_param(x: T) -> Unit { () }
fn bad_pair(x: Pair<NoSuchA, Option<Int, Int>>) -> Unit { () }
fn bad_fn(f: fn(NoSuchB, NoSuchC) -> Int) -> Unit { () }
fn bad_let() -> Unit { let x: fn(NoSuchD, Int) -> Int = |a: Int, b: Int| -> Int { 0 }; () }
fn bad_err_arg(x: Option<Int>) -> Option<Int> { None<!>() }
fn take_mov<T: forget>(x: T) -> Unit { forget x }
fn main() -> Unit { take_mov<Pin>(Pin { n: 1 }) }
