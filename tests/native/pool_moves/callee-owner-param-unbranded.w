// As callee-owner-param-through-call with `Pool[N]` and `Pool[_; N]` unbranded.
struct N: forget copy { v: Int }
fn grow(p: Pool[_; N]) -> Pool[_; N] { for i in 0..100 { let h = gen_new(p, N { v: i }); }; p }
fn f[pn: Panic](p: Pool[N]) -> Int { let g = gen_new(p, N { v: 1 }); let q = grow(p); let x = gen_get[pn](g).v; destroy q; x }
fn main[al: Alloc, pn: Panic]() -> Int { f[pn](pool[al]()) }
