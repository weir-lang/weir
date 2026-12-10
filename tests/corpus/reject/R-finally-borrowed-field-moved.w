// corpus.md §5.K.6 R-finally-borrowed-field-moved ❌ R-Escape

// `finally` owns the fields it reads: a borrow of `self.s` depends on that field, which `let t = self.s; destroy t` ends before `r` is read (decision 260). Object-liveness monitor.
//~ ERROR R-Escape @15
//~ UNCHECKED violation object-liveness
struct Inner: destruct { n: Int } drop { event("inner") }
effect Get { tail op get() -> Int; }
struct St: destruct { a: Inner }
handler H(s: St) for Get {
    tail get() { self.s.a.n }
    finally {
        let r = &self.s;
        let t = self.s;
        destroy t;
        let n = r.a.n;
        ()
    }
}
fn main() -> Unit { with d = H(St { a: Inner { n: 1 } }) { let v = d.get(); () } }
