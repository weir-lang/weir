// corpus.md §5.K.208 R-clause-limit-its-op-does-not-declare ❌ R-Conform clause 9: clauses write on a callback parameter a limit where the op declares none, a narrower one, a wider one, and `portable`
// No perform holds the closure to what the clause writes: `go`'s calls `poke` in an extent `within soft` (hole, found by stream PortRules, decision 16694).
//~ ERROR R-Conform @15
//~ ERROR R-Conform @16
//~ ERROR R-Conform @17
//~ ERROR R-Conform @18
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
limit wide = names only {Alloc, Free} ground {heap, block, halt, foreign};
effect Go { tail op go(f: fn() -> Int) -> Int; }
effect Wd { tail op wd(f: fn() -> Int within wide) -> Int; }
effect So { tail op so(f: fn() -> Int within soft) -> Int; }
effect Po { tail op po(f: fn() -> Int) -> Int; }
handler H for Go { tail go(f: fn() -> Int within soft) { f() } }
handler W for Wd { tail wd(f: fn() -> Int within soft) { f() } }
handler S for So { tail so(f: fn() -> Int within wide) { f() } }
handler P for Po { tail po(f: fn() -> Int portable) { f() } }
fn main() -> Int {
    let n = with g = H { g.go(|| -> Int { poke(3) }) };
    let m = with g = W { g.wd(|| -> Int { poke(3) }) };
    let k = with g = S { g.so(|| -> Int { 3 }) };
    n +% m +% k +% with g = P { g.po(|| -> Int { 3 }) }
}
