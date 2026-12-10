// corpus.md §5.W.28 R-foreign-shape ❌ W-Root clause 6: the root supplies a foreign effect only in a shape it can: one `link` and one `model` handler, with the link's attributes, no fields, no type parameters, root capabilities without edges, `tail` or `terminal` ops, and to `main` alone

// `Bad`'s `fallible` op is no call of C; `BadLib` takes `Throw`, whose root op aborts; `BadSim` has state the root has no value for and is `shared` where the linked handler is not; `DescSim2` is a second model; `Lone` has a model and no linked handler; a test is handed the effect by no root.
//~ ERROR W-Root @13
//~ ERROR W-Root @14
//~ ERROR W-Root @17
//~ ERROR W-Root @18
//~ ERROR W-Root @20
effect Desc { tail op close(fd: i32) -> i32; }
effect Bad { fallible op go() -> Int; }
effect Lone { tail op go() -> Int; }
extern "C" fn c_close(fd: i32) -> i32 with { block } link "close";
handler BadLib for Bad link { tail go() { 0 } }
handler BadSim(n: Int) for Bad model shared { tail go() { self.n } }
handler DescLib for Desc link { tail close(fd: i32) { c_close(fd) } }
handler DescSim for Desc model { tail close(fd: i32) { 0i32 } }
handler DescSim2 for Desc model { tail close(fd: i32) { 1i32 } }
handler LoneSim for Lone model { tail go() { 0 } }
#[test]
fn t[f: Desc]() -> Unit { let r = f.close(3i32); () }
fn main[f: Desc]() -> Int { from<i32, Int>(f.close(3i32)) }
//| effect Desc {
//|     fn close(fd: i32) -> i32;
//| }
//|
//| effect Bad {
//|     fallible fn go() -> Int;
//| }
//|
//| effect Lone {
//|     fn go() -> Int;
//| }
//|
//| extern "C" fn c_close(fd: i32) -> i32 with {block} link "close";
//|
//| handler BadLib: link for Bad with t: Throw<Str> {
//|     fn go() {
//|         0
//|     }
//| }
//|
//| handler BadSim(n: Int): shared model for Bad {
//|     fn go() {
//|         self.n
//|     }
//| }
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
//| handler DescSim2: model for Desc {
//|     fn close(fd: i32) {
//|         1i32
//|     }
//| }
//|
//| handler LoneSim: model for Lone {
//|     fn go() {
//|         0
//|     }
//| }
//|
//| #[test]
//| fn t() with Desc {
//|     let r = close(3i32);
//| }
//|
//| fn main() -> Int with Desc {
//|     Int::from(close(3i32))
//| }
