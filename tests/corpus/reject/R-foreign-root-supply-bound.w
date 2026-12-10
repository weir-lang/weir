// corpus.md §5.K.203 R-foreign-root-supply-bound ❌ R-Bound: the root installs a foreign effect's handlers over its own `Alloc`, which the clauses' bound does not admit
// (kills `src/check/handlers.rs:1846:9: replace Checker<'p>::root_supplies with ()`; decision 6231) `DescLib` and `DescSim` each hand their `a` to `rt`, within `realtime`, so their clauses need `a`'s row within `{halt}`; the root supplies them its `Alloc`, whose row holds `heap` (W-Root clause 6, R-Bound at each parameter). The mutant checked no root supply and accepted the program. Unchecked, `effect-row` charges the root heap inside `rt`.
//~ ERROR R-Bound @11
//~ ERROR R-Bound @12
//~ UNCHECKED violation effect-row
// --- shared setup ---
struct V: forget { x: Int }
effect Desc { tail op close(fd: i32) -> i32; }
extern "C" fn c_close(fd: i32) -> i32 with { block } link "close";
fn rt[a: Alloc]() -> Int within realtime { let v = new[a] V { x: 1 }; let r = v.x; forget v; r }
handler DescLib[a: Alloc] for Desc link { tail close(fd: i32) { let r = rt[a](); c_close(fd) } }
handler DescSim[a: Alloc] for Desc model { tail close(fd: i32) { let r = rt[a](); 0i32 } }
fn main[f: Desc]() -> Int { if f.close(3i32) == 0i32 { 0 } else { 1 } }
