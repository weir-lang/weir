// corpus.md §5.D.1 R-row-unknown-effect ❌ W-Name (clause 8): each atom of a written row, an extern's or a capability bound's, is a ground atom or a declared effect
// `alloc_c` means `Alloc`: accepted, its row let it through `f`'s limit, which excludes `Alloc`.
//~ ERROR W-Name @6
//~ ERROR W-Name @8
effect E { tail op o() -> Int; }
extern "C" fn alloc_c(n: Int) -> Int with {Alocc} { n }
fn f() -> Int within names except {Alloc} { alloc_c(1) }
fn g[e: E row {Alocc}]() -> Int { e.o() }
fn main() -> Int { f() }
