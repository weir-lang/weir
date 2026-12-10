// corpus.md §5.D R-escape-region ❌ R-Escape

// --- shared setup ---
struct Ast: forget { n: Int }
fn parse_ast[a: Alloc](src: Int) -> Box[_] Ast { new[a] Ast { n: src } }
// --- case ---
//~ ERROR R-Escape @8
fn leak[a: Alloc](src: Int) -> Box[_] Ast { let s = arena[a](); with s { parse_ast[s.alloc](src) } }
fn main[alloc: Alloc, fr: Free]() -> Unit { let b = leak[alloc](1); destroy b }
//| fn leak(src: &str) -> Ast with Alloc { let s = arena(); with s { parse(src) } }
