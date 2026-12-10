// corpus.md §5.W.28 R-foreign-handle-abort ❌ R-Edge: a foreign handle is linear, so one live across an abort edge is leaked on that path, a connection never closed

// `Conn` is consumed only by `close`, natively `fclose`; `t.throw` unwinds `main` with `c` live and unguarded. Run unchecked, the model's handle reaches the unwind and the linear monitor fires.
//~ ERROR R-Edge @14
//~ UNCHECKED violation linear
struct Conn: linear { p: Ptr[foreign] u8 }
effect Db { tail op open() -> Conn; tail op close(c: Conn) -> i32; }
extern "C" fn c_open() -> Ptr[foreign] u8 with { block } link "tmpfile";
extern "C" fn c_close(p: Ptr[foreign] u8) -> i32 with { block } link "fclose";
handler DbLib for Db link { tail open() { unsafe { Conn { p: c_open() } } } tail close(c: Conn) { match c { Conn(p) => c_close(p) } } }
handler DbSim for Db model { tail open() { unsafe { Conn { p: ptr_from_addr<u8>(1usize) } } } tail close(c: Conn) { match c { Conn(_) => 0i32 } } }
fn main[d: Db, t: Throw<Str>]() -> Int {
    let c = d.open();
    t.throw("boom");
    from<i32, Int>(d.close(c))
}
