// corpus.md §5.K.62 R-fallible-abort-error-borrow-fixes-nothing ❌ W-Type, W-Name, R-HandOut: an `abort` value whose type mentions a reported mistake (`&y` of an ill-typed `y`) fixes no answer type; the next one, `Bool`, does
// Decision 3750: `check_clause`'s `abort_ty` is the first `abort` value's type that mentions no `Error`, since `clause_with_ty` filters only `Error` itself, so `&Error` became the answer type and matched the body's `Int`. Now `abort(true)` fixes `Bool` and the body's `Int` is W-Type; the `W-Name` and the `R-HandOut` of `&y` are as before. No monitor: a type error.
//~ ERROR W-Type @8
//~ ERROR W-Name @7
//~ ERROR R-HandOut @7
effect P { fallible op peek(x: Int) -> Unit; }
handler H for P { fallible peek(x: Int) { let y = nope; if coin() { abort(&y) } else { abort(true) } } }
fn main() -> Int { let r = with h = H { h.peek(3); 5 }; r }
