// corpus.md §5.J A-envelope-inner-exempt ✅ R-envelope-inner-suspends's neighbours: the callback's handler encloses the op's, is supplied `tail` (no edge), is installed in the callback itself, or the op is supplied `tail`, whose clause runs at the perform site; each also through a function's capability parameters (decision 16150)
//~ OUTCOME value 27
// --- shared setup ---
effect O { once op o(f: fn() -> Int) -> Int; }
effect I { once op i() -> Int; }
handler HO for O shared { once o(f: fn() -> Int) cont k { let x = f() on_abort { cancel k }; resume k(x) } }
handler HI for I shared { once i() cont k { resume k(3) } }
handler TO for O shared { tail o(f: fn() -> Int) { f() } }
handler TI for I shared { tail i() { 3 } }
fn g[c: O shared, d: I]() -> Int { c.o(|| -> Int { d.i() }) }
fn encloses() -> Int { with b = HI { with a = HO { a.o(|| -> Int { b.i() }) +% g[a, b]() } } }
fn no_edge() -> Int { with a = HO { with b = TI { a.o(|| -> Int { b.i() }) +% g[a, b]() } } }
fn tail_clause() -> Int { with a = TO { with b = HI { a.o(|| -> Int { b.i() }) +% g[a, b]() } } }
fn inside() -> Int { with a = HO { a.o(|| -> Int { with b = HI { b.i() } }) } }
fn by_name() -> Int { with b = HI { with a = HO {
    let f = fn[c: O shared any, d: I any] || -> Int { c.o(|| -> Int { d.i() }) };
    f[a, b]()
} } }
fn handed() -> Int { with b = HI { with a = HO { with c = TI { a.o(|| -> Int { b.i() +% c.i() -% 3 }) } } } }
fn main() -> Int { encloses() +% no_edge() +% tail_clause() +% inside() +% by_name() +% handed() }
