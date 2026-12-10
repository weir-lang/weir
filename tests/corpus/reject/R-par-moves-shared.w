// corpus.md §5.K.18 R-par-moves-shared ❌ R-Par

// A branch moves `b`, a `finally` local the branches share (object-liveness monitor). (executor mutation pass; kills `check_var`'s `<` → `==` and `<` → `>`)
//~ ERROR R-Par @10
//~ UNCHECKED violation object-liveness
struct B: forget { v: Int }
effect E { tail op get() -> Int; }
handler C[th: Threads] for E shared cross {
    tail get() { 0 }
    finally { let b = B { v: 1 }; par[th] i in 0..2 { let x = b; () } }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.get() } }
