// corpus.md §5.K.6 R-borrow-shared-clause-param-store ❌ W-Type
// As R-borrow-shared-arg-store through an op: the clause stores `x` through its shared `&S` parameter, which the perform site hands no write access (decision 301).
//~ ERROR W-Type @7
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
effect Put { tail op put(s: &S, x: &Int) -> Unit; }
handler H() for Put { tail put(s: &S, x: &Int) { s.r = x } }
fn main() -> Int {
    let outer = 1;
    let s = S { r: &outer };
    with h = H() {
        { let inner = 2; h.put(&s, &inner) };
        *s.r
    }
}
