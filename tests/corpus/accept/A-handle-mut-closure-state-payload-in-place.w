// corpus.md §5.S.2 A-handle-mut-closure-state-payload-in-place ✅ value 5: R-handle-mut-closure-state-writer with the `Int` in the `Rc`'s payload, written in place by the closure, `(*self.h).v = 5`, and read by the clause after
// A handle's own payload stays writable in place through any copy (decision 82; decision 7713): the write dereferences no `&mut`, and what every copy reaches is storage none freezes.
//~ OUTCOME value 5
struct S2: forget { v: Int }
fn run0(g: fn() -> Unit) -> Unit { g() }
effect Poke { tail op poke() -> Int; }
handler HP(mut h: &Rc[heap] S2) for Poke { tail poke() { run0(|| -> Unit { (*self.h).v = 5; }); (*self.h).v } }
fn main[al: Alloc]() -> Int { let b = rc[al](S2 { v: 0 }); let v = with c0 = HP(&b) { c0.poke() }; destroy b; v }
