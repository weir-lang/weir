// corpus.md §5.W.28 A-foreign-root-exit-two ✅ W-Root clause 6: `main` naming two foreign effects, exiting through the root's `Exit`: the abort leaving `main` runs both root installations' exits, innermost first, under the interpreter and natively

// `Kv` is installed inside `Db` (capability order), so `e.exit(3u8)` runs `Kv`'s `finally`, then `Db`'s, then ends the run `exit 3`. Both exits are one node of `main`'s check (`Edge::RootFinally`), visited where an abort leaves `main`.
//~ OUTCOME exit 3
effect Db { tail op get() -> i32; }
extern "C" fn c_get() -> i32 with { block } link "getpid";
handler DbLib[o: Stdout] for Db link { tail get() { c_get() } finally { o.write("db done\n"); } }
handler DbSim[o: Stdout] for Db model { tail get() { 7i32 } finally { o.write("db done\n"); } }
effect Kv { tail op put(x: i32) -> i32; }
extern "C" fn c_abs(x: i32) -> i32 with { block } link "abs";
handler KvLib[o: Stdout] for Kv link { tail put(x: i32) { c_abs(x) } finally { o.write("kv done\n"); } }
handler KvSim[o: Stdout] for Kv model { tail put(x: i32) { x } finally { o.write("kv done\n"); } }
fn main[d: Db, k: Kv, e: Exit]() -> Int {
    let x = d.get();
    let y = k.put(x);
    e.exit(3u8);
    from<i32, Int>(y)
}
