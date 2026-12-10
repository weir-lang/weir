// corpus.md §5.N R-exit-scratch-escape ❌ R-Escape
// Nearest reject to `A-exit-scratch-escape`: returning `Box[scratch] Ir` (allocated in `scratch`) from `compile` instead of emitting into the caller's region `r` is rejected by R-Escape (region-liveness monitor).
//~ ERROR R-Escape @16
//~ UNCHECKED violation region-liveness
struct Ast: forget { nodes: Int }
struct Ir: forget { ops: Int }

fn parse<s: region>[a: Alloc[s]](src: Int) -> Box[s] Ast { new[a] Ast { nodes: src +% 1 } }
fn lower<s: region>[a: Alloc[s]](ast: &Box[s] Ast) -> Box[s] Ir { new[a] Ir { ops: ast.nodes +% 10 } }

fn compile_leak<r: region>[a: Alloc[r]](src: Int) -> Box[_] Ir {
    let scratch = arena[a]();
    let ast = with scratch { parse[scratch.alloc](src) };
    let ir = with scratch { lower[scratch.alloc](&ast) };
    destroy ast;
    ir
}

fn main[al: Alloc]() -> Int {
    let b = compile_leak[al](5);
    let v = b.ops;
    forget b;
    v
}
//| fn compile(src: &str) -> Ir with Alloc {
//|     let scratch = arena();
//|     let ast = with scratch { parse(src) };
//|     with scratch { lower(&ast) }               // ERROR R-Escape: `Ir in scratch` escapes `scratch`
//| }
