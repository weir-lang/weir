// corpus.md §5.K.196 R-mut-gate-array-operand-in-error ❌ W-Name, W-Type: an array built-in's operand whose type is already in error (`x` bound to a call of no function) adds no W-Type of its own, as `&x` or `x`; a shared borrow of it, written or held in a local, handed to `array_replace`, which writes, is still W-Type
// (kills, as of b3dd1345, `src/check/array.rs:186:13: delete match arm Some(Ty::Error) in Checker<'p>::array_arg` (W-Type @9); `array_operand`'s `230:17: delete match arm Ty::Error` (W-Type @10) and `233:13: delete match arm Ty::Error` (W-Type @11); and `array_arg`'s `175:43: replace match guard m.is_mut() || !writes with true` (no W-Type @12) and `180:46` the same (no W-Type @14)) Unchecked, the call of no function is ill-formed.
//~ ERROR W-Name @8
//~ ERROR W-Type @12
//~ ERROR W-Type @14
//~ UNCHECKED ill-formed
fn main() -> Int {
    let x = nope();
    let y = array_get(&x, 0usize);
    let v = array_view(&x);
    let w = array_view(x);
    let z = array_replace(&x, 0usize, 1);
    let r = &x;
    let u = array_replace(r, 0usize, 1);
    0
}
