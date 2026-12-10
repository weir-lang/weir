// corpus.md §5.L.2 R-cont-copied-resume-twice ❌ R-Kinds, W-Move, W-ExplicitDrop

// A `copy` struct holding a continuation duplicates it, and the clause resumes the same continuation twice (resume monitor).
//~ ERROR R-Kinds @8
//~ ERROR W-ExplicitDrop @11
//~ ERROR W-Move @11
//~ UNCHECKED violation resume
struct C: forget copy { k: Cont[Unit, once] }
effect Park { once op park() -> Unit; }
handler Twice[al: Alloc] for Park {
    once park() cont k { let c = C { k: k }; let d = c; let k1 = c.k; let k2 = d.k; resume k1(()); resume k2(()) }
}
fn main[al: Alloc]() -> Unit { with p = Twice[al] { p.park() } }
//| struct C: forget copy { k: Cont[Unit, once] }
//| once park() cont k { let c = C { k: k }; let d = c; let k1 = c.k; let k2 = d.k; resume k1(()); resume k2(()) }
