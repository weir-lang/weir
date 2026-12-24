// corpus.md §5.J A-envelope-inner-ops ✅ R-envelope-inner-suspends's neighbours: the edges counted are those of the ops the callback performs itself, at the kinds supplied, so another op of `b` that may abort does not count, nor does it for glue, which cannot abort; a closure handed on installs the op's handler itself, inside what it is supplied (decision 16150)
//~ OUTCOME value 14
// --- shared setup ---
effect O { once op o(f: fn() -> Int) -> Int; }
effect I { once op i() -> Int; }
handler HO for O shared { once o(f: fn() -> Int) cont k { let x = f() on_abort { cancel k }; resume k(x) } }
handler HI for I shared { once i() cont k { resume k(3) } }
effect M { once op i() -> Int; fallible op f() -> Int; }
handler HM for M shared { tail i() { 3 } fallible f() { abort(2) } }
effect L { tail op log() -> Int; fallible op fail() -> Int; }
handler HL for L shared { tail log() { 1 } fallible fail() { abort(0) } }
struct E: destruct { x: Int } drop[l: L] { let v = l.log(); }
fn g[c: O shared, d: M]() -> Int { c.o(|| -> Int { d.i() }) }
fn supplied() -> Int { with a = HO { with b = HM { a.o(|| -> Int { b.i() }) +% g[a, b]() } } }
fn glue() -> Int { with a = HO { with b = HL { a.o(|| -> Int { let s = E { x: 1 }; destroy[b] s; 5 }) } } }
fn under[d: I](f: fn[d: I any]() -> Int) -> Int { f[d]() }
fn own() -> Int { with b = HI { under[b](fn[d: I any] || -> Int { with a = HO { a.o(|| -> Int { d.i() }) } }) } }
fn main() -> Int { supplied() +% glue() +% own() }
