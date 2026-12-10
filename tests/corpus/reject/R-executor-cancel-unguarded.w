// corpus.md §5.L.2 R-executor-cancel-unguarded ❌ W-ExplicitDrop

// `readable` is `once`; the executor may cancel it, and the unwind drops `g` without its destructor (explicit-drop monitor).
//~ ERROR W-ExplicitDrop @7
//~ UNCHECKED violation explicit-drop
struct G: destruct { n: Int } drop { event("drop") }
fn main() -> Int { with io = LocalExecutor { let g = G { n: 1 }; io.readable(); destroy g; 1 } }
//| with io = LocalExecutor { let g = G { n: 1 }; io.readable(); destroy g; 1 }
