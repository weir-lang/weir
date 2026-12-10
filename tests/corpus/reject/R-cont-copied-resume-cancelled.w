// corpus.md §5.L.2 R-cont-copied-resume-cancelled ❌ R-Kinds, W-Move, W-ExplicitDrop

// As R-cont-copied-resume-twice, but the clause cancels one copy and resumes the other (resume monitor). A `copy` struct holding a continuation duplicates it, so the clause resumes a continuation it already cancelled.
//~ ERROR R-Kinds @8
//~ ERROR W-ExplicitDrop @11
//~ ERROR W-Move @11
//~ UNCHECKED violation resume
struct C: forget copy { k: Cont[Unit, once] }
effect Park { once op park() -> Unit; }
handler Undo for Park {
    once park() cont k { let c = C { k: k }; let d = c; let k1 = c.k; let k2 = d.k; cancel k1; resume k2(()) }
}
fn main() -> Unit { with p = Undo { p.park() } }
//| once park() cont k { let c = C { k: k }; let d = c; let k1 = c.k; let k2 = d.k; cancel k1; resume k2(()) }
