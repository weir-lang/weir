// corpus.md §5.S.2 R-loan-handle-rc-callee-getrandom ❌ W-Type: a callee given `h: &Rc[heap] S2` hands the payload's `&mut n` to `op_getrandom`, which writes the bytes, then borrows them again through `h` (R-Loan clause 15 at a device op's `&mut Slice u8` operand, decision 7195)
// R-loan-handle-rc-callee-holder-write's device form; accepted at `bd8dc47bf`, and by the `device_args` mutant that writes through every operand but the `&mut Slice u8` one (decision 7341). W-Type rejects handing the op `(*h).r`, a copy of the `&mut` out of storage reached past the handle (W-Type clause 15), the one report: R-Loan's at `&*(*h).r`, where the op's write (`write_through_operand`) ended `h`'s entry loan (`param_loan`), went with decision 7770. Unchecked, frozen-referent reports the borrow taken after the write. R-handle-mut-loan-handle-rc-callee-getrandom-read-before is the former neighbour.
//~ ERROR W-Type @7
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Array[4] u8 }
fn wr[sy: Sys](h: &Rc[heap] S2) -> u8 {
    sys_run[sy](op_getrandom(array_view_mut((*h).r)));
    byte_at(array_view(&*(*h).r), 1usize)
}
fn main[al: Alloc, sy: Sys]() -> u8 {
    let n: Array[4] u8 = array_repeat(0u8, 4);
    let b = rc[al](S2 { r: &mut n });
    let x = wr[sy](&b);
    destroy b;
    x
}
