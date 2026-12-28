// corpus.md §5.G R-bound-closures-own-capability-is-no-terminal-one ❌ R-Bound: `held` asks that its `Panic` halts, and the closure hands it its own, whose type says that it may unwind
//~ ERROR R-Bound @8
//~ UNCHECKED violation linear
struct Tx: linear { n: Int }
fn held[p: Panic {panic: terminal}](i: Int) -> Int { let t = Tx { n: i }; if i == 0 { p.panic("x") } else { () }; match t { Tx(n) => n } }
handler CatchP for Panic { raise panic(m: Str) { 0 } }
fn cp(f: fn[p: Panic]() -> Int) -> Int { with p = CatchP { f[p]() } }
fn main() -> Int { cp(fn[p: Panic] || -> Int { held[p](0) }) }
