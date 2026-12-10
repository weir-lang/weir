// corpus.md §5.L.17 R-tracked-cont-narrower ❌ W-Type

// A continuation consumes what it is resumed with: a `Cont[Tracked]` parked in a `Queue[Tracked[File]]` would be resumed with an owner holding a `File`, which the body releases without `Fs` (ambient monitor).
//~ ERROR W-Type @10
//~ UNCHECKED violation ambient
effect Fs { tail op close(fd: Int) -> Unit; }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
effect Get { once op get() -> Tracked; }
handler Later[al: Alloc](mut q: Queue[Tracked[File], once]) for Get {
    once get() cont k { push(self.q, k) }
    finally {
        let k = pop(self.q);
        let u = tracked_arena[al]();
        let x = alloc_ref(u, File { fd: 1 });
        resume k(u);
        drop_empty(self.q)
    }
}
fn main[al: Alloc]() -> Unit { with g = Later[al](queue()) { let t = g.get(); destroy t } }
//| effect Get { once op get() -> Tracked; }
//| handler Later(q: Queue[Tracked[File], once]) for Get {
//|     once get() cont k { push(self.q, k) }
//|     finally { let k = pop(self.q); let u = tracked_arena(); let x = alloc_ref(u, File { fd: 1 }); resume k(u); drop_empty(self.q) }
//| }
//| fn main() -> Unit { with g = Later(queue()) { let t = g.get(); destroy t } }
