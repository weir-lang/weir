// corpus.md §5.K.7 A-fnvalue-alias-callback ✅ W-FnValue

// `let h = g` names callback `g`'s code, so a call of `h` is a call of `g` (decision 751): its abort crosses the guard that consumes `r`, and `main`'s throwing closure is within `helper`'s envelope (`value 2`, trace `caught`).
//~ OUTCOME value 2
//~ TRACE caught
handler Catch for Throw { raise throw(m: Str) { event("caught"); 2 } }
struct R: linear { n: Int }
fn eat(r: R) -> Unit { discard r }
fn helper(g: fn() -> Unit) -> Int {
    let r = R { n: 1 };
    let h = g;
    h() on_abort { eat(r) };
    eat(r);
    1
}
fn main() -> Int {
    with t = Catch { helper(|| -> Unit { t.throw("x") }) }
}
