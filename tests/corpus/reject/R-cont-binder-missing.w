// corpus.md §5.L.18 R-cont-binder-missing ❌ W-Cont

// A `once` clause must bind its continuation. A `once` clause must bind its continuation (`cont k`).
//~ ERROR W-Cont @6
effect Park { once op park() -> Unit; }
handler H for Park { once park() { () } }
fn main() -> Unit { with p = H { p.park() } }
//| effect Park { once op park() -> Unit; }
//| handler H for Park { once park() { () } }
//| fn main() -> Unit { with p = H { p.park() } }
