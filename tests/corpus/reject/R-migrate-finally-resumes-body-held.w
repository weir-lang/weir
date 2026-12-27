// corpus.md §5.K.207 R-migrate-finally-resumes-body-held ❌ R-Migrate: a `finally` resumes the body, which suspends under a migrating handler while the `with`'s value waits
// What the body does past the point it was suspended at its handler's `finally` does. (decision 16720).
//~ ERROR R-Migrate @11
//~ UNCHECKED violation migration
effect Park { once op park() -> Unit; }
handler P[al: Alloc portable](mut q: Queue[Unit, once]) for Park {
    once park() cont k { push(self.q, k); rc[al](2) }
    finally { let k = pop(self.q); let r = resume k(()); destroy r; drop_empty(self.q) }
}
fn main[al: Alloc]() -> Int {
    with io = WorkStealing { let v = with p = P[al](queue()) { p.park(); shield { io.readable() }; rc[al](1) }; let x = *v; destroy v; x }
}
