// corpus.md §5.D A-rc-forget-glue ✅ forget affine struct with drop glue is forgotten without running glue

// A `forget` struct may have drop glue, which `forget` never runs. Rc is not involved: the payload is a non-portable `affine` struct. Value 1, no trace.
//~ OUTCOME value 1
//~ TRACE
struct Stats: forget affine { hits: Int } drop { event("stats") }
fn main() -> Int { let c = Stats { hits: 1 }; forget c; 1 }
//| struct Stats: forget affine { hits: Int } drop { event("stats") }
//| fn main() -> Int { let c = Stats { hits: 1 }; forget c; 1 }
