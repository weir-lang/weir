// corpus.md §5.K.23 R-guard-store-in-scope-holder-once ❌ R-Escape
// A guard stores a borrow of its own `s` into `p`, in scope outside it: the guard's block end reports it, and the abort path's summary drops `s` from `p`, so the later read of `*p` is not reported again (decision 313).
//~ ERROR R-Escape @12
//~ ERROR R-Escape @13
//~ UNCHECKED violation borrow-liveness
struct B: forget { v: Int }
fn risky[t: Throw](x: Int) -> Int { if x > 0 { t.throw("bad") } else { x } }
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn main() -> Int {
    let y = 0;
    let p = &y;
    let v = with t = Catch { risky[t](1) on_abort { let s = B { v: 3 }; p = &s.v } };
    *p +% v
}
