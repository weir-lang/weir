// corpus.md §5.L.5 R-discard-cont ❌ R-Linear

// `discard k` abandons the suspended body; `g`'s destructor never runs (resume monitor).
//~ ERROR R-Linear @8
//~ UNCHECKED violation resume
struct G: destruct { v: Int } drop { event("drop") }
effect Park { linear op park() -> Unit; }
handler Sched for Park { linear park() cont k { discard k } }
fn main() -> Unit { with s = Sched { let g = G { v: 1 }; s.park(); destroy g } }
//| handler Sched for Park { linear park() cont k { discard k } }
