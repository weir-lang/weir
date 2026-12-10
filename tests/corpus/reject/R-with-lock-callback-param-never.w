// corpus.md §5.L.17 R-with-lock-callback-param-never ❌ W-Type
// A `with_lock` callback typed `|r: !|` does not admit the `&mut Tracked[File]` it is handed, so its body is not unreachable and `k` is never released (hole H14)
//~ ERROR W-Type @10
//~ UNCHECKED violation explicit-drop
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn main[al: Alloc, l: Lock]() -> Int {
    let t = tracked_arena[al](); let x = alloc_ref(t, File { fd: 1 }); let m = mutex(t);
    let v = l.with_lock(&m, |r: !| -> Int { let k = tracked_arena[al](); r });
    with fs = FsLog { destroy m };
    v
}
