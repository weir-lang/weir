// corpus.md §5.L.17 A-with-lock-callback-param-wider ✅ W-Type
// A `with_lock` callback consumes the `&mut` it is handed, so its parameter type must admit `&mut T`, not the reverse (decision 239): a callback whose parameter covers more than the mutex's `Tracked[File]` is accepted (value `1`, trace `close`).
//~ OUTCOME value 1
//~ TRACE close
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
struct B: destruct { x: Int } drop { event("b") }
fn main[al: Alloc, l: Lock]() -> Int {
    let t = tracked_arena[al]();
    let x = alloc_ref(t, File { fd: 1 });
    let m = mutex(t);
    let v = l.with_lock(&m, |r: &mut Tracked[File, B]| -> Int { 1 });
    with fs = FsLog { destroy m };
    v
}
