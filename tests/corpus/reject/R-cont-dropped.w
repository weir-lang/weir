// corpus.md §5.K.2 R-cont-dropped ❌ R-Linear

// A `once` clause that neither resumes nor cancels `k` drops a linear `Cont`.
//~ ERROR R-Linear @7
//~ UNCHECKED violation resume
effect Park { once op park() -> Unit; }
handler Dropper for Park { once park() cont k { () } }
fn main() -> Unit { with p = Dropper { p.park() } }
//| handler Dropper for Park { once park() cont k { () } }
