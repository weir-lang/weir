// R-Migrate naming both migrations of `both[a, w]()` (decision 6190): the installed `strict`
// `WorkStealing`, and the migrating handler `a`'s written `migrates` admits.
fn both[a: Io, b: Io]() -> Unit { a.readable(); b.readable() }
fn f[a: Io migrates, al: Alloc, fr: Free](x: Int) -> Int {
    with w = WorkStealing { let r = rc[al](x); both[a, w]() on_abort { destroy r }; let v = *r; destroy r; v }
}
fn main[al: Alloc, fr: Free]() -> Int { with l = LocalExecutor { f[l, al, fr](1) } }
