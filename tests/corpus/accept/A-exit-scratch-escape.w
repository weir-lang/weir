// corpus.md §5.N A-exit-scratch-escape ✅ design §1.2: scratch arena whose result escapes to the caller's region
// `compile<r: region>` creates a local `scratch = arena[a]()` backed by the caller's allocator `a: Alloc[r]`, activates `scratch` around `parse` and `lower` (producing `Box[scratch] Ast` and `Box[scratch] Ir`), emits `Box[r] Bytecode` into the caller's region `r` outside `with scratch` (guarding `ast` and `ir` across the potentially fallible `a`), and destroys `ast` and `ir` outside any `with scratch` using `free⟨scratch⟩` from the owner (R-Owner, R-Home).
//~ OUTCOME value 21
//~ TRACE emit
enum CompileError: forget copy { BadInput }
struct Ast: forget { nodes: Int }
struct Ir: forget { ops: Int }
struct Bytecode: forget { bytes: Int }

fn parse<s: region>[a: Alloc[s], t: Throw<CompileError>](src: Int) -> Box[s] Ast {
    if src < 0 { t.throw(BadInput) } else { new[a] Ast { nodes: src +% 1 } }
}

fn lower<s: region>[a: Alloc[s]](ast: &Box[s] Ast) -> Box[s] Ir {
    new[a] Ir { ops: ast.nodes +% 10 }
}

fn emit<r: region, s: region>[a: Alloc[r]](ir: &Box[s] Ir) -> Box[r] Bytecode {
    event("emit");
    new[a] Bytecode { bytes: ir.ops +% 5 }
}

pub fn compile<r: region>[a: Alloc[r] {alloc: tail}, t: Throw<CompileError>](src: Int) -> Box[r] Bytecode {
    let scratch = arena[a]();
    let ast = with scratch { parse[scratch.alloc, t](src) };
    let ir = with scratch { lower[scratch.alloc](&ast) };
    let out = emit[a](&ir) on_abort { destroy ir; destroy ast };
    destroy ir;
    destroy ast;
    out
}

handler CatchCompile for Throw<CompileError> {
    raise throw(e: CompileError) {
        match e { BadInput => 0 }
    }
}

fn main[al: Alloc]() -> Int {
    let caller_arena = arena[al]();
    let bc = with caller_arena {
        with t = CatchCompile {
            let b = compile[caller_arena.alloc, t](5);
            let n = b.bytes;
            destroy b;
            n
        }
    };
    bc
}
//| fn compile(src: &str) -> Bytecode with Alloc, Throw<CompileError> {
//|     let scratch = arena();                     // region value: second-class, lives on the stack
//|     let ast = with scratch { parse(src)? };    // ast: Ast in scratch
//|     let ir  = with scratch { lower(&ast) };
//|     ir.emit()                                  // allocates in the caller's ambient region
//| }                                              // ast, ir destroyed here, outside any `with scratch`: legal (R-Owner)
