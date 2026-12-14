// An owner parameter: the callee makes a handle, moves the parameter through a growing call and reads the handle.
struct N: forget copy { v: Int }
fn grow<r: region>(p: Pool[r; N]) -> Pool[r; N] { for i in 0..100 { let h = gen_new(p, N { v: i }); }; p }
fn f<r: region>[pn: Panic](p: Pool[r; N]) -> Int { let g = gen_new(p, N { v: 1 }); let q = grow(p); let x = gen_get[pn](g).v; destroy q; x }
fn main[al: Alloc, pn: Panic]() -> Int { f[pn](pool[al]()) }
