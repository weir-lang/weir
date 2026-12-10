// corpus.md §5.D A-scratch-owner-drop ✅ R-Owner

// --- shared setup ---
struct Ast: forget { n: Int }
fn parse_ast[a: Alloc](src: Int) -> Box[_] Ast { new[a] Ast { n: src } }
// --- case ---
// destroyed outside the activation, while the owner is still in scope (design §1.2) `ast` is destroyed outside the activation, with `free⟨scratch⟩` from the owner (R-Owner).
//~ OUTCOME value 7
fn main[al: Alloc]() -> Int {
    let scratch = arena[al]();
    let ast = with scratch { parse_ast[scratch.alloc](7) };
    let n = ast.n;
    destroy ast;
    n
}
//| let scratch = arena();
//| let ast = with scratch { parse(src)? };
//| let n = ast.len();
//| }                                                          // destroy(ast) uses free⟨scratch⟩ from the owner
