// corpus.md §5.K.80 R-gen-set-value-borrows-panic-reach ❌ R-Loan: `gen_set[pn]` owns its value, which borrows `shared` handler `p`'s state, at its panic site, where entering `pn` enters `p` (its Δ_inst): the owned value is handed to the entry check as an argument, exclusive, which `p`'s `shared` mode does not admit
// Kills `src/check/builtins.rs:1498:59: replace == with != in Checker<'p>::finish_panic_site`. `W` is not linear, so `own_operand` holds nothing and the site's own value is released before the site: only the `with_v` origins carry it to `entry_check`. The pool `q` holding what `W`'s glue reads is a typed borrower, not exclusive, so `p`'s `shared` entry admits it. With the mutant the value is not handed and the program is accepted. Static only: the clause reads `p`.
//~ ERROR R-Loan @13
effect Peek { tail op peek() -> &Int; }
handler P(n: Int) for Peek shared { tail peek() { &self.n } }
handler Pn[p: Peek] for Panic { raise panic(m: Str) { let r = p.peek(); let n = *r; event("caught") } }
struct W: destruct { r: &Int } drop { let v = *self.r; event("wdrop") }
fn main[al: Alloc]() -> Int {
    let z = 0;
    with p = P(1) {
        let q = pool[al]();
        let g = gen_new(q, W { r: &z });
        with pn = Pn[p] { let old = gen_set[pn](g, W { r: p.peek() }); destroy old };
        destroy q;
        1
    }
}
