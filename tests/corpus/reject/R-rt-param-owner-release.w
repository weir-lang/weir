// corpus.md §5.K.58 R-rt-param-owner-release ❌ R-BoundSupply: `realtime` code releases owners it is handed, whose backings are not in view: by `destroy`, by `gen_free`, by a helper's `destroy`, and at its scope's end
// R-Owner clauses 5, 7, 10: a release gives the owner's storage back through its backing, so through an owner whose backing is not in view it charges `Free` (`gen_free` in `rt_f`, `destroy p` in `rt_d`, the implicit release of `s` where `rt_a` ends; `gen_new` in `rt_f` charges `Alloc` as before) and a call handing it to a helper that releases it charges `Alloc` (the helper may allocate or release); before, only allocation was charged (decision 5421). Unchecked, `effect-row` fires where the pool's backing frees through the root `Alloc` inside `rt_d`. The implicit release has no witness of its own: the interpreter releases a by-value owner parameter after the callee's frame is gone. Under `realtime`'s open names that charge is admitted in the body; the summary's entry of the backing makes each call in `main` hand the function the root `Alloc` backing, whose clause row `{heap, block, halt}` `realtime` excludes (R-BoundSupply clause 2, decision 5600), one call per line.
//~ ERROR R-BoundSupply @25
//~ ERROR R-BoundSupply @26
//~ ERROR R-BoundSupply @27
//~ ERROR R-BoundSupply @28
//~ UNCHECKED violation effect-row
struct Q: forget { x: Int }
handler CatchPanic for Panic { raise panic(m: Str) { 0 } }
fn kill(p: Pool[Int]) -> Int { destroy p; 1 }
fn rt_f(p: Pool[Int]) -> Int within realtime {
    let g = gen_new(p, 1);
    let h = with pa = CatchPanic() { gen_free[pa](p, g) };
    destroy p;
    h
}
fn rt_d(p: Pool[Int]) -> Int within realtime { destroy p; 1 }
fn rt_k(p: Pool[Int]) -> Int within realtime { kill(p) }
fn rt_a(s: Arena) -> Int within realtime { 1
}
fn full[al: Alloc]() -> Pool[Int] { let p = pool[al](); let g = gen_new(p, 3); p }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Q { x: 5 });
    rt_d(full[al]())
        +% rt_f(pool[al]())
        +% rt_k(full[al]())
        +% rt_a(a)
}
