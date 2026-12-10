// corpus.md §5.P R-bound-infer-alias-row ❌ R-Bound

// `fn h[c: Rd]() -> Int { g[c]() }` with `fn g[c: Rd]() -> Int within rdrow`, `limit rdrow = names only {Rd, Signal} ground {}`: R-BoundSupply at `g[c]` blames `c`'s row, at `rdrow`'s value. A handler that writes to `Stderr` does not satisfy it. `g` runs within `rdrow`, so `h` infers the row of `rdrow` for `c`; `Logged` writes to `Stderr`. Unchecked, `effect-row` fires at that write, which `Logged`'s clause makes inside `g`.
//~ ERROR R-Bound @11
//~ UNCHECKED violation effect-row
effect Rd { tail op read() -> Int; }
handler Logged[s: Stderr] for Rd { tail read() { s.write("x"); 1 } }
limit rdrow = names only {Rd, Signal} ground {};
fn g[c: Rd]() -> Int within rdrow { c.read() }
fn h[c: Rd]() -> Int { g[c]() }
fn main[s: Stderr]() -> Int { with c = Logged[s] { h[c]() } }
