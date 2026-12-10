// corpus.md §5.K.11 A-cont-push-local-struct ✅ A clause pushes `k` into `s.q` for a local `s: S`, pops and resumes it, then destroys `s`

// a field of an owned local is an owned queue. A clause may store its continuation in a queue field of a struct it owns: the place is owned through a local, not `self`, so the clause owns it (R-ContCapture, decision 145).
//~ OUTCOME value 0
effect Park { once op park() -> Unit; }
struct S: destruct { q: Queue[Unit, once] } drop { drop_empty(self.q) }
handler P[al: Alloc] for Park {
    once park() cont k {
        let s = S { q: queue() };
        push(s.q, k);
        let k2 = pop(s.q);
        resume k2(());
        destroy s
    }
}
fn main[al: Alloc]() -> Int {
    with p = P[al] { p.park() };
    0
}
