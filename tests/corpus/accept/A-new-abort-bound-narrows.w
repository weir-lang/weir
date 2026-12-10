// corpus.md §5.L.3 A-new-abort-bound-narrows ✅ Destroying the value of an aborted `new` needs its glue's capabilities only where the allocation may abort: `mk`'s inferred bound narrows `alloc` to `tail` instead (`value 1`, trace `close`)

// `mk` has no `Fs`, so destroying the `File` of an aborted allocation would fail R-DropRow. That failure needs the A edge of `a.alloc` (R-Bound), so inference narrows `a` to `{ alloc: tail }`, and `main` supplies the root's `Alloc` (decision 451).
//~ OUTCOME value 1
//~ TRACE close
effect Fs { tail op close(fd: Int) -> Unit; }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
handler RealFs for Fs { tail close(fd: Int) { event("close") } }
fn mk[a: Alloc](fd: Int) -> Box[_] File { new[a] File { fd: fd } }
fn main[alloc: Alloc, fr: Free]() -> Int {
    with fs = RealFs { let b = mk[alloc](1); destroy b; 1 }
}
