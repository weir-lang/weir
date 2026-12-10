// corpus.md §5.W.28 R-foreign-realtime ❌ R-BoundSupply: a foreign capability's clause row is its linked externs' declared rows, so a `realtime` function, whose alias excludes `block`, is not handed one

// The root's signature for `Desc` has row `{block}`, `c_close`'s declared row through `DescLib`'s clause, whichever handler a build installs; the model blocks on nothing, but it stands in for the linked handler, so the interpreter charges each op on it the linked clause's row, and the effect-row monitor fires in `rt`.
//~ ERROR R-BoundSupply @11
//~ UNCHECKED violation effect-row
effect Desc { tail op close(fd: i32) -> i32; }
extern "C" fn c_close(fd: i32) -> i32 with { block } link "close";
handler DescLib for Desc link { tail close(fd: i32) { c_close(fd) } }
handler DescSim for Desc model { tail close(fd: i32) { 0i32 } }
fn rt[f: Desc](fd: i32) -> i32 within realtime { f.close(fd) }
fn main[f: Desc]() -> Int { from<i32, Int>(rt[f](3i32)) }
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
//| fn rt(fd: i32) -> i32 within realtime with Desc {
//|     close(fd)
//| }
//|
//| fn main() -> Int with Desc {
//|     Int::from(rt(3i32))
//| }
