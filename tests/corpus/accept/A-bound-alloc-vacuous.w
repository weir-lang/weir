// corpus.md §5.P.3 A-bound-alloc-vacuous ✅ `fn mk[l: Lg, a: Alloc](n: Int) -> Int { l.log("a"); alloc_raw<Int>[a](1usize); l.log("b"); n }` holds the exclusive `l` across `a.alloc`, supplied `Bump`, an `Alloc` handler declared `strict`

// An `Alloc` clause never migrates (R-AllocNoSuspend), so the default bound already does not, and `Bump` satisfies it. Value 1, trace `a, alloc, b`. Before decision 139 inference narrowed `a` to `any`, which `Bump`'s policy did not satisfy.
//~ OUTCOME value 1
//~ TRACE a, alloc, b
effect Lg { tail op log(m: Str) -> Unit; }
handler L for Lg { tail log(m: Str) { event(m) } }
handler Bump[up: Alloc] for Alloc region up strict { fallible alloc(l: Layout) { event("alloc"); up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn mk[l: Lg, a: Alloc](n: Int) -> Int { l.log("a"); alloc_raw<Int>[a](1usize); l.log("b"); n }
fn main[al: Alloc]() -> Int { with l = L { with a = Bump[al] { mk[l, a](1) } } }
