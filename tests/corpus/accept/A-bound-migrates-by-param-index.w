// corpus.md §5.K.17 A-bound-migrates-by-param-index ✅ `g1` and `g2` migrate by their `Mig` parameter at index 0 and 1; `f1`/`f2` hold an `Rc` across the calls, and the summaries (computed for `e` first) blame `m`, not the local `HQ`

// Outcome value 3. (decision 126 mutation pass; kills `by_params` → `None`/`Some({})`/`Some({0})`/`Some({1})`, its `delete !`, its guard → `false`, and both `==` → `!=`)
//~ OUTCOME value 3
//~ TRACE go, go, go, go
effect Q { tail op q() -> Unit; }
effect Mig { tail op go() -> Unit; }
handler HQ for Q { tail q() { () } }
handler Stay for Mig { tail go() { event("go") } }
fn g1[x: Mig, a: Q]() -> Unit { a.q(); x.go() }
fn g2[a: Q, x: Mig]() -> Unit { a.q(); x.go() }
fn e[m: Mig]() -> Unit { with q = HQ { g1[m, q](); g2[q, m]() } }
fn f1[m: Mig, al: Alloc, fr: Free]() -> Int { let r = rc[al](1); with q = HQ { g1[m, q]() }; let v = *r; destroy r; v }
fn f2[m: Mig, al: Alloc, fr: Free]() -> Int { let r = rc[al](2); with q = HQ { g2[q, m]() }; let v = *r; destroy r; v }
fn main[al: Alloc, fr: Free]() -> Int { with m = Stay { e[m](); f1[m, al, fr]() +% f2[m, al, fr]() } }
