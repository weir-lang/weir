// corpus.md §5.K.14 R-closure-cap-escape-forms ❌ R-Escape

// A closure depends on every capability it names — by perform, call or `with` capability argument, `destroy[…]` or `new[…]` — so calling it after the `with` ended is R-Escape. (kills `src/check/walk.rs:72:5: replace cap_arg_names with ()`; `src/check/walk.rs:89:9: delete match arm ExprKind::Destroy{caps, var} in names_in_block`; `src/check/walk.rs:99:9: delete match arm ExprKind::Perform{cap, ..} | ExprKind::Par{cap, ..} in names_in_block`; `src/check/walk.rs:102:9: delete match arm ExprKind::With{caps, ..} in names_in_block`; `src/check/walk.rs:103:9: delete match arm ExprKind::New{cap, ..} in names_in_block`) A closure depends on every capability it names, however it names it (perform, call or `with` capability argument, `destroy[…]`, `new[…]`): each escapes its `with`, and each call after it ends is R-Escape.
//~ ERROR R-Escape @23
//~ ERROR R-Escape @24
//~ ERROR R-Escape @25
//~ ERROR R-Escape @26
//~ ERROR R-Escape @27
//~ ERROR R-Escape @28
//~ ERROR R-Escape @29
//~ ERROR R-Escape @30
//~ ERROR R-Escape @31
//~ ERROR R-Escape @32
//~ UNCHECKED violation ambient
effect E { tail op ping() -> Unit; }
handler H(n: Int) for E { tail ping() { event("ping") } }
handler X[h: E] for E { tail ping() { h.ping() } }
handler MyAlloc[up: Alloc] for Alloc region up { fallible alloc(l: Layout) { event("alloc"); up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
struct G: destruct {} drop[e: E] { e.ping() }
struct P: forget { x: Int }
fn use_[h: E]() -> Unit { h.ping() }
fn main[alloc: Alloc]() -> Int {
    let a = with h = H(0) { || -> Unit { h.ping() } };
    let b = with h = H(0) { || -> Unit { use_[h]() } };
    let c = with h = H(0) { || -> Unit { with x = X[h] { () } } };
    let d = with h = H(0) { || -> Unit { let g = G {}; destroy[h] g } };
    let e = with m = MyAlloc[alloc] { || -> Int { let p = new[m] P { x: 1 }; let v = p.x; destroy p; v } };
    a();
    b();
    c();
    d();
    e()
}
//|     let a = with h = H(0) { || -> Unit { h.ping() } };
//|     let b = with h = H(0) { || -> Unit { use_[h]() } };
//|     let c = with h = H(0) { || -> Unit { with x = X[h] { () } } };
//|     let d = with h = H(0) { || -> Unit { let g = G {}; destroy[h] g } };
//|     let e = with m = MyAlloc[alloc] { || -> Int { let p = new[m] P { x: 1 }; let v = p.x; destroy p; v } };
//|     a();
//|     b();
//|     c();
//|     d();
//|     e()
