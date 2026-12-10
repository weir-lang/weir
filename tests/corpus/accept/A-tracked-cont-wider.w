// corpus.md §5.L.17 A-tracked-cont-wider ✅ W-Type

// A `Cont[Tracked[File]]` may wait in a `Queue[Tracked]`: resuming it with an owner holding less is safe (value `()`).
//~ OUTCOME value ()
//~ TRACE
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
effect Get { once op get() -> Tracked[File]; }
handler Later[al: Alloc](mut q: Queue[Tracked, once]) for Get {
    once get() cont k { push(self.q, k) }
    finally { let k = pop(self.q); let u = tracked_arena[al](); resume k(u); drop_empty(self.q) }
}
fn main[al: Alloc]() -> Unit { with fs = FsLog { with g = Later[al](queue()) { let t = g.get(); destroy t } } }
//| effect Get { once op get() -> Tracked[File]; }
//| handler Later(q: Queue[Tracked, once]) for Get {
//|     once get() cont k { push(self.q, k) }
//|     finally { let k = pop(self.q); let u = tracked_arena(); resume k(u); drop_empty(self.q) }
//| }
