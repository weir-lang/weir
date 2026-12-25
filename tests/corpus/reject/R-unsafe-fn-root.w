// corpus.md §5.V R-unsafe-fn-root ❌ R-UnsafeScope: `main`, a `#[test]` and a `linear` struct's abort consumer are called by no `unsafe` block, so none is an `unsafe fn` (clause 12)
//~ ERROR R-UnsafeScope @6
//~ ERROR R-UnsafeScope @7
//~ ERROR R-UnsafeScope @8
#[on_abort = close] struct Conn: linear { id: Int }
unsafe fn close(c: Conn) -> Unit { match c { Conn(_) => () } }
#[test] unsafe fn closes() -> Unit { unsafe { close(Conn { id: 1 }) } }
unsafe fn main() -> Int { 0 }
