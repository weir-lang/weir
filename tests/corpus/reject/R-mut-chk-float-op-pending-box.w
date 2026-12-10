// corpus.md §5.K.194 R-mut-chk-float-op-pending-box ❌ W-Type, W-ExplicitDrop: a float built-in holds its first operand while the second runs, so a `break` there abandons the pending `Box` (decision 3886)
// Kills `check_float_op`'s `i + 1 < args.len()` replaced with `i + 1 == args.len()` or `i + 1 > args.len()`, which held no operand but the last, so the `break` abandoned nothing pending. As R-break-pending-box, through `fadd`; the operands' types are W-Type besides.
//~ ERROR W-ExplicitDrop @9
//~ ERROR W-Type @9
//~ UNCHECKED violation explicit-drop
struct N: forget { x: Int }
fn main[alloc: Alloc]() -> Int {
    loop {
        let z = fadd(new[alloc] N { x: 1 }, break 0);
    }
}
