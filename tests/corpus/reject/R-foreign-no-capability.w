// corpus.md §5.W.28 R-foreign-no-capability ❌ W-Name: a function that does not name the foreign effect among its capabilities cannot reach its ops: authority comes only from the root through capabilities

//~ ERROR W-Name @8
effect Desc { tail op close(fd: i32) -> i32; }
extern "C" fn c_close(fd: i32) -> i32 with { block } link "close";
handler DescLib for Desc link { tail close(fd: i32) { c_close(fd) } }
handler DescSim for Desc model { tail close(fd: i32) { 0i32 } }
fn sneak(fd: i32) -> i32 { f.close(fd) }
fn main() -> Int { from<i32, Int>(sneak(3i32)) }
