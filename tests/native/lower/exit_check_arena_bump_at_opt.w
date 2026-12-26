// Roadmap exit check 1: at `-O`, a bump allocation in an activated arena compiles to a pointer bump
// on the fast path (`icmp` + `getelementptr` + `store`), with only the slow-path refill calling
// into the runtime (`@weir_rt_arena_refill`) and no `@weir_rt_heap_alloc` call.
// Replaces tests/native.rs `exit_check_arena_bump_at_opt`.
struct Ast: forget { n: Int }
fn parse_ast[a: Alloc](src: Int) -> Box[_] Ast { new[a] Ast { n: src } }
fn main[al: Alloc]() -> Int {
    let scratch = arena[al]();
    let ast = with scratch { parse_ast[scratch.alloc](7) };
    let n = ast.n;
    destroy ast;
    n
}

//> outcome: value 7
//> trace:
