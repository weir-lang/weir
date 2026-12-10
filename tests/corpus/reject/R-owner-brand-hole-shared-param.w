// corpus.md §5.K.55 R-owner-brand-hole-shared-param ❌ W-Name, W-Type: an `&mut` argument for an `&T` parameter fills no brand hole
// `rd<Pool>(&mut a)` passes `&mut Pool[a;]` where `&Pool` is expected (W-Type: no `&mut` to `&` coercion at a call). The parameter's head differs from the argument's, so `params_at` finds no part for `T`, the result is an unbranded `&Pool`, and `*m` names no region (W-Name). (kills `src/check/calls.rs:331:14: replace match guard param.same_head(arg) with true in params_at`)
//~ ERROR W-Type @10
//~ ERROR W-Name @11
struct Node: forget copy { key: Int, hits: Int }
fn rd<T>(p: &T) -> &T { p }
fn main[al: Alloc]() -> Int {
    let a = pool[al]();
    let g = gen_new(a, Node { key: 3, hits: 0 });
    let m = rd<Pool>(&mut a);
    let r = if gen_live(*m, g) { 1 } else { 0 };
    destroy a;
    r
}
