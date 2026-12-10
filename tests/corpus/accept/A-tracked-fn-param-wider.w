// corpus.md §5.L.17 A-tracked-fn-param-wider ✅ W-Type

// A closure whose parameter covers more than the callback type's may take its place: it is ready to release more (value `()`).
//~ OUTCOME value ()
//~ TRACE
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn call[al: Alloc](f: fn(Tracked) -> Unit) -> Unit { let t = tracked_arena[al](); f(t) }
fn main[al: Alloc]() -> Unit { with fs = FsLog { call[al](|t: Tracked[File]| -> Unit { destroy t }) } }
//| fn call[al: Alloc](f: fn(Tracked) -> Unit) -> Unit { let t = tracked_arena[al](); f(t) }
//| fn main[al: Alloc]() -> Unit { with fs = FsLog { call[al](|t: Tracked[File]| -> Unit { destroy t }) } }
