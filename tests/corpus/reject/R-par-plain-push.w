// corpus.md §5.K.18 R-par-plain-push ❌ R-Par

// `push(self.q, k)` in a clause is a plain write (R-SharedState), so `finally` may not run `par`. Static only. (executor mutation pass; kills `plain_write`'s `push`/`pop` guard → `false` and `||` → `&&`)
//~ ERROR R-Par @9
effect Park { once op park() -> Unit; }
handler S[th: Threads](mut q: Queue[Unit, once]) for Park shared strict cross {
    once park() cont k { push(self.q, k) }
    finally {
        par[th] i in 0..2 { () };
        let k = pop(self.q);
        resume k(());
        drop_empty(self.q)
    }
}
fn main[th: Threads]() -> Int { with s = S[th](queue()) { s.park() }; 0 }
