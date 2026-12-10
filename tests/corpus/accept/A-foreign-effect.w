// corpus.md §5.W.28 A-foreign-effect ✅ W-Root clause 6, W-Link clause 2: a foreign effect over libc's `close`: the root supplies `main` the linked handler natively and the model under the interpreter, whose two answers `weir explore` walks; user code installs the model as a mock and decorates the root's capability with a handler of its own

// `c_close` declares `block` and has no block: only `DescLib`'s clause calls it, so code reaches `close` only through `Desc`'s op, whose clause row (`block`) every row naming `Desc` carries. `main` is checked once under the root's signature for `Desc`, which reads both `DescLib` and `DescSim`, so the verdict is the same whichever a build installs (design Principle 5). A native build calls `close(99)`, which fails; the interpreter's model answers by `coin()`, and the native outcome is among the explored ones.

//~ OUTCOME value 11
effect Desc { tail op close(fd: i32) -> i32; }
extern "C" fn c_close(fd: i32) -> i32 with { block } link "close";
handler DescLib for Desc link { tail close(fd: i32) { c_close(fd) } }
handler DescSim for Desc model { tail close(fd: i32) { if coin() { 0i32 } else { 0i32 -% 1i32 } } }
// A decorator over whichever `Desc` it is given: the root's, here.
handler Counted[f: Desc](mut n: Int) for Desc {
    tail close(fd: i32) { self.n = self.n +% 1; f.close(fd) }
}

fn shut[f: Desc](fd: i32) -> Int {
    if f.close(fd) == 0i32 { event("closed"); 0 } else { event("close failed"); 1 }
}

// A mock: the model installed by user code, as a test would.
fn mocked() -> Int { with f = DescSim { shut[f](3i32) } }

fn main[f: Desc]() -> Int {
    let a = with g = Counted[f](0) { shut[g](99i32) +% shut[g](98i32) };
    a *% 5 +% mocked()
}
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
//|         if coin() { 0i32 } else { -1i32 }
//|     }
//| }
//|
//| // A decorator over whichever `Desc` it is given: the root's, here.
//| handler Counted(mut n: Int) for Desc with f: Desc {
//|     fn close(fd: i32) {
//|         self.n = self.n +% 1;
//|         f.close(fd)
//|     }
//| }
//|
//| fn shut(fd: i32) -> Int with Desc {
//|     if close(fd) == 0i32 {
//|         event("closed");
//|         0
//|     } else {
//|         event("close failed");
//|         1
//|     }
//| }
//|
//| // A mock: the model installed by user code, as a test would.
//| fn mocked() -> Int {
//|     with DescSim { shut(3i32) }
//| }
//|
//| fn main() -> Int with Desc {
//|     let a = with Counted(0) { shut(99i32) +% shut(98i32) };
//|     a *% 5 +% mocked()
//| }
