// corpus.md §5.K.22 R-borrow-shared-state-field-store ❌ W-Type, R-Store
// As R-borrow-shared-clause-param-store through the handler's state: `self.s` is a shared `&S`, so `self.s.r = x` writes read-only storage (decision 301). Borrow-liveness monitor.
//~ ERROR R-Store @8
//~ ERROR W-Type @8
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
effect Put { tail op put(x: &Int) -> Unit; }
handler H(mut s: &S) for Put { tail put(x: &Int) { self.s.r = x } }
fn main() -> Int {
    let outer = 1;
    let s = S { r: &outer };
    with h = H(&s) {
        { let inner = 2; h.put(&inner) };
        *s.r
    }
}
