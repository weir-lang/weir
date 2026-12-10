// corpus.md §5.W.12 R-param-declares-origins ❌ W-Type: a parameter's borrow declares no origins, `&mut {g} T` and `&{g} T` alike
// Braces after `&` or `&mut` in a parameter's type are an origin list, which only a result declares: a parameter's referent is its argument's. Static only.
//~ ERROR W-Type @6
//~ ERROR W-Type @7
struct E: forget { hp: Int, atk: Int }
fn f(a: &mut {g} E, b: &mut {g} E) -> Unit { () }
fn h(a: &{g} E) -> Unit { () }
fn main() -> Int { 0 }
