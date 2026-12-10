// corpus.md §5.W.8 A-init-guard-closure-local ✅ R-Init: a closure made in an `on_abort` block initialises its own `uninit` local field by field
// The closure's `s` begins and ends inside the closure, which the guard calls on the abort path: its initialisation is a write on that path like any other, judged where `s`'s scope ends (R-Init clause 4). Rejected before decision 733, which removed the blanket ban on initialising inside a guard (`Ctx::in_guard`, decision 427); renamed from R-init-guard-closure-local.
//~ OUTCOME unwind "m"
struct S: forget copy { a: Int, b: Int }
fn main[t: Throw]() -> Int {
    t.throw("m") on_abort {
        let f = || -> Int {
            let s: S = uninit;
            s.a = 1;
            s.b = 2;
            s.a
        };
        let v = f();
        ()
    };
    0
}
