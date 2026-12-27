// corpus.md §5.K.207 R-init-guard-aborts-in-guard ❌ R-Init: a guard whose own `with` catches an abort before it sets `x` leaves `x` unset
// A guard is judged on what each abort within it finds. (decision 16714).
//~ ERROR R-Init @5
handler Catch for Throw { raise throw(m: Str) {} }
fn f() -> Int { let x: Int = uninit; with t = Catch { t.throw("e") on_abort { with u = Catch { if coin() { u.throw("e") } else {}; x = 1 } } }; x }
fn main() -> Int { f() }
