// corpus.md §5.K.12 A-migrate-user-executor ✅ R-Migrate

// A user-written `strict` executor `once readable() cont k { migrate(); resume k(()) }`; `c = rc(x)` is created after the suspension (`value 1`). A user-written `strict` executor may migrate while it holds the continuation: the body's state at the suspension is portable (`c` is created after it).
//~ OUTCOME value 1
handler Hop for Io shared strict { once readable() cont k { migrate(); resume k(()) } }
fn wait[io: Io]() -> Unit { io.readable() }
fn main[alloc: Alloc, fr: Free]() -> Int { with io = Hop { let x = 1; wait[io](); let c = rc[alloc](x); let v = *c; destroy c; v } }
