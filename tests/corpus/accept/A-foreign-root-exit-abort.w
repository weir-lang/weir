// corpus.md §5.W.28 A-foreign-root-exit-abort ✅ W-Root clause 6: an abort leaving `main` runs the exit of the root's installation of its foreign effect, a node of `main`'s check: the handle is closed before the throw, and the handler's `finally` runs on the unwind

// The mutation fuzzer's finding (seed 1, mutants 19902, 55567 and 99415 of R-foreign-handle-abort): with no handle live at `t.throw`, the program is accepted, and the unwind crosses the root's installation of `DbSim` around `main`, which the walk recorded as a `with` exit with no site (`unconformed[finally]`): the check's graph had no node for the root's `with`. Now `main`'s check visits it (`Edge::RootFinally`) where an abort leaves `main`; there nothing is left to judge, since the abort ended `main` (R-Edge at the throw) and clause 7 leaves the handler no state and its `finally` no edge. Natively `root_entry` runs `DbLib`'s `finally` on the unwind too.
//~ OUTCOME unwind "boom"
struct Conn: linear { p: Ptr[foreign] u8 }
effect Db { tail op open() -> Conn; tail op close(c: Conn) -> i32; }
extern "C" fn c_open() -> Ptr[foreign] u8 with { block } link "tmpfile";
extern "C" fn c_close(p: Ptr[foreign] u8) -> i32 with { block } link "fclose";
handler DbLib[o: Stdout] for Db link {
    tail open() { unsafe { Conn { p: c_open() } } }
    tail close(c: Conn) { match c { Conn(p) => c_close(p) } }
    finally { o.write("db closed\n"); }
}
handler DbSim[o: Stdout] for Db model {
    tail open() { unsafe { Conn { p: ptr_from_addr<u8>(1usize) } } }
    tail close(c: Conn) { match c { Conn(_) => 0i32 } }
    finally { o.write("db closed\n"); }
}
fn main[d: Db, t: Throw<Str>]() -> Int {
    let c = d.open();
    let r = d.close(c);
    t.throw("boom");
    from<i32, Int>(r)
}
