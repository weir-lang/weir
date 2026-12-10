// corpus.md §5.S.2 R-closure-handed-received-rc-reb-precision ❌ W-ClosureBorrow: a known over-refusal (decision 7774): `f` reborrows its `& &Rc[heap] S2` parameter, `hh = &*x`, and hands `run0` a closure calling `r1(hh)`, which only reads through the `&mut` the payload holds
// The call's write-back (R-Store clause 4) lets `r1` store what `hh` reaches into the storage `hh` reaches, but nothing the parameter's own storage already holds; `x`'s entry loan (decision 6724) made the `Rc` behind `*x` part of that storage. With entry loans deleted (decision 7770), `*x` and the `Rc`, both behind `&` and read-only there (W-Type clause 15), count as gaining borrows of the `Rc` and its payload, a store into storage the closure does not own, so the closure cannot be handed on. Master accepted it and the run is quiet. Pinned so a change that recovers it shows as a verdict change; the program calls the closure by name instead (W-ClosureBorrow clause 4) or captures `x` itself.
//~ ERROR W-ClosureBorrow @7
struct S2: forget { r: &mut Int }
fn run0(g: fn() -> Unit) -> Unit { g() }
fn r1(y: & &Rc[heap] S2) -> Unit { let t = *(**y).r; }
fn f(x: & &Rc[heap] S2) -> Int { let hh = &*x; run0(|| -> Unit { r1(hh); }); 0 }
fn main[al: Alloc]() -> Int { let n = 0; let b = rc[al](S2 { r: &mut n }); let rb = &b; let v = f(&rb); destroy b; v }
