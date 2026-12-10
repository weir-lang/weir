// corpus.md §5.W.28 R-foreign-extern-outside ❌ W-Link clause 2: a linked extern with authority is called only in a `link` handler, so code reaches it only through its foreign effect's op: not from a function, nor from the model

// `raw_close` would perform `block` with no capability, a row no caller sees (research/ffi.md §6 E4); the model runs in the interpreter, which has no C. Run unchecked, the interpreter reaches `c_close`, which has no model: ill-formed.
//~ ERROR W-Link @10
//~ ERROR W-Link @11
//~ UNCHECKED ill-formed
effect Desc { tail op close(fd: i32) -> i32; }
extern "C" fn c_close(fd: i32) -> i32 with { block } link "close";
handler DescLib for Desc link { tail close(fd: i32) { c_close(fd) } }
handler DescSim for Desc model { tail close(fd: i32) { c_close(fd) } }
fn raw_close(fd: i32) -> i32 { c_close(fd) }
fn main[f: Desc]() -> Int { from<i32, Int>(raw_close(3i32)) +% from<i32, Int>(f.close(4i32)) }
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
//|         c_close(fd)
//|     }
//| }
//|
//| fn raw_close(fd: i32) -> i32 {
//|     c_close(fd)
//| }
//|
//| fn main() -> Int with Desc {
//|     Int::from(raw_close(3i32)) +% Int::from(close(4i32))
//| }
