// corpus.md §5.P A-bound-two-migrating-causes ✅ `fn f[a: Io, b: Io, al: Alloc, fr: Free](x: Int) -> Int { let r = rc[al](x); both[a, b](); let v = *r; destroy r; v }` with `fn both[a: Io, b: Io]() -> Unit { a.readable(); b.readable() }`

// the call is a migration point through both parameters while `r` is held, a fact with two causes, so both narrow to `any`. Two `LocalExecutor`s satisfy them. Value 1.
//~ OUTCOME value 1
fn both[a: Io, b: Io]() -> Unit { a.readable(); b.readable() }
fn f[a: Io, b: Io, al: Alloc, fr: Free](x: Int) -> Int { let r = rc[al](x); both[a, b]() on_abort { destroy r }; let v = *r; destroy r; v }
fn main[al: Alloc, fr: Free]() -> Int { with l = LocalExecutor { with m = LocalExecutor { f[l, m, al, fr](1) } } }
