// corpus.md §5.K.2 R-escape-region-live ❌ R-Escape

// --- shared setup ---
struct Ast: forget { n: Int }
fn parse_ast[a: Alloc](src: Int) -> Box[_] Ast { new[a] Ast { n: src } }
// --- case ---
// The box escapes its arena, which is released at `leak`'s exit while the box is still live (region-liveness).
//~ ERROR R-Escape @10
//~ UNCHECKED violation region-liveness
fn leak[a: Alloc](src: Int) -> Box[_] Ast { let s = arena[a](); with s { parse_ast[s.alloc](src) } }
fn main[alloc: Alloc, fr: Free]() -> Int { let b = leak[alloc](1); let n = b.n; destroy b; n }
//| fn leak[a: Alloc](src: Int) -> Box[_] Ast { let s = arena[a](); with s { parse_ast[s.alloc](src) } }
