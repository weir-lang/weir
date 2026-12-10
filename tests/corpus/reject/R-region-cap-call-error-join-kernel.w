// corpus.md §5.K.68 R-region-cap-call-error-join-kernel ❌ R-Owner, W-Type, R-UnusedCap: a call whose `o.alloc` is used outside `with o` is typed `{error}`, and `&y` of its result joins no `&Int`
// weir types a call whose capability arguments do not resolve `{error}` (`check_fn_call`); the kernel model typed it by the callee's result, missing the W-Type of the `if` (decision 3566; `model-frag-diff` seed 10113).
//~ ERROR R-Owner @10
//~ ERROR R-UnusedCap @6
//~ ERROR W-Type @11
fn g1[c1: Alloc](a0: Int) -> Int { a0 }
fn main[rt4: Alloc]() -> Int {
    let x = 0;
    let o = arena[rt4]();
    let y = g1[o.alloc](1);
    let r = if coin() { &x } else { &y };
    *r
}
