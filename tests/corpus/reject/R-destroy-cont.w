// corpus.md §5.K.3 R-destroy-cont ❌ R-Linear

// a continuation is linear, and dropping it does not consume it (monitor: resume).
//~ ERROR R-Linear @7
//~ UNCHECKED violation resume
effect Park { once op park() -> Unit; }
handler Drop for Park { once park() cont k { destroy k } }
fn main() -> Unit { with p = Drop { p.park() } }
//| handler Drop for Park { once park() cont k { destroy k } }
