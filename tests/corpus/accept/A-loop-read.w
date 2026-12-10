// corpus.md §5.K.1 A-loop-read ✅ W-Move A loop may read an outer value that it does not move


//~ OUTCOME unwind "done"
struct Cnt: forget { n: Int }
fn main[t: Throw]() -> Unit {
    let c = Cnt { n: 0 };
    loop { if c.n == 0 { t.throw("done") } else { () } }
}
//| let c = Cnt { n: 0 };
//| loop { if c.n == 0 { t.throw("done") } else { () } }   // unwind "done"
