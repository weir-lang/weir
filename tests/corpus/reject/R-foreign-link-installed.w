// corpus.md §5.W.28 R-foreign-link-installed ❌ W-Root clause 6: only the root installs a foreign effect's `link` handler: a `with` of it in user code would be authority from nowhere

// A `link` handler's clauses call linked externs with authority, so whoever installs it holds the library's authority; the root supplies it to `main`, which names `Desc` in its capabilities. Run unchecked, the interpreter reaches `c_close`, which has no model: ill-formed.
//~ ERROR W-Root @10
//~ UNCHECKED ill-formed
effect Desc { tail op close(fd: i32) -> i32; }
extern "C" fn c_close(fd: i32) -> i32 with { block } link "close";
handler DescLib for Desc link { tail close(fd: i32) { c_close(fd) } }
handler DescSim for Desc model { tail close(fd: i32) { 0i32 } }
fn main() -> Int { with f = DescLib { from<i32, Int>(f.close(3i32)) } }
//| effect Desc {
//|     fn close(fd: i32) -> i32;
//| }
//|
//| extern "C" fn c_close(fd: i32) -> i32 with {block} link "close";
//|
//| handler DescLib: link for Desc {
//|     fn close(fd: i32) {
//|         c_close(fd)
//|     }
//| }
//|
//| handler DescSim: model for Desc {
//|     fn close(fd: i32) {
//|         0i32
//|     }
//| }
//|
//| fn main() -> Int {
//|     with DescLib { Int::from(close(3i32)) }
//| }
