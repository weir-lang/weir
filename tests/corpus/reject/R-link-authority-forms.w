// corpus.md §5.W.28 R-link-authority-forms ❌ W-Link clause 2: a linked extern with authority (a non-empty row) has no block, since its effect's model handler is its model, and a pure one has a block, its model

//~ ERROR W-Link @6
//~ ERROR W-Link @7
effect Desc { tail op close(fd: i32) -> i32; }
extern "C" fn c_close(fd: i32) -> i32 with { block } link "close" { 0i32 }
extern "C" fn c_abs(x: i32) -> i32 with {} link "abs";
handler DescLib for Desc link { tail close(fd: i32) { c_close(fd) } }
handler DescSim for Desc model { tail close(fd: i32) { 0i32 } }
fn main[f: Desc]() -> Int { from<i32, Int>(f.close(3i32)) }
//| effect Desc {
//|     fn close(fd: i32) -> i32;
//| }
//|
//| extern "C" fn c_close(fd: i32) -> i32 with {block} link "close" {
//|     0i32
//| }
//|
//| extern "C" fn c_abs(x: i32) -> i32 link "abs";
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
//| fn main() -> Int with Desc {
//|     Int::from(close(3i32))
//| }
