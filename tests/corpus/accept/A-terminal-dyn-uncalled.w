// corpus.md §5.O.1 A-terminal-dyn-uncalled ✅ R-terminal-dyn-helper-call-diverges' neighbour: the clause boxes a looping closure but no code it runs calls the box; a helper it calls takes a callback, not a box
// Decision 2590: divergence is charged at a box's calls, not at its literal, so a box handed to a helper that never calls it, then destroyed, adds none. A called local is a box only when its innermost binding is neither a `fn` parameter nor a `let` of a closure, so `each`'s callback (shadowed in an inner block by an `Int`) and `local`'s closure, which a `with` yields, are not boxes and the clause stays terminating.
//~ OUTCOME halt "x"
//~ TRACE shadow, cb, fatal:x
fn keep(g: &Box[_] dyn fn() -> Unit) -> Unit { () }
fn each(cb: fn() -> Unit) -> Unit { { let cb = 1; event("shadow") }; cb() }
fn local[al: Alloc]() -> Int { let s = arena[al](); let h = with s { |n: Int| -> Int { n +% 1 } }; h(1) }
effect K { terminal op die() -> !; }
handler Die[f: Fatal, al: Alloc, fr: Free] for K {
    terminal die() {
        let g = dyn[al] || -> Unit { loop {} };
        keep(&g);
        destroy[fr] g;
        each(|| -> Unit { event("cb") });
        let v = local[al]();
        f.fatal("x")
    }
}
fn main[f: Fatal, al: Alloc, fr: Free]() -> Unit {
    with k = Die[f, al, fr] { k.die() }
}
