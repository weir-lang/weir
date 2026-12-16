// corpus.md §5.S.2 R-handle-mut-loan-handle-rc-callee-getrandom-read-before ❌ W-Type: R-loan-handle-rc-callee-getrandom's former neighbour, the bytes read through `h` before `op_getrandom` writes them (decision 7195), which nothing observes: rejected all the same
// Formerly A-loan-handle-rc-callee-getrandom-read-before, value 0, accepted by R-Loan's precision. Under decision 82 (decision 7711) copying an `&mut` out of storage reached past a handle is rejected (K1); a reader reborrows it `&*`, whether or not anything uses the target afterwards.
//~ ERROR W-Type @7
struct S2: forget { r: &mut Array[4] u8 }
fn wr[sy: Sys](h: &Rc[heap] S2) -> u8 {
    let t = byte_at(array_view(&*(*h).r), 1usize);
    sys_run[sy](op_getrandom(array_view_mut((*h).r)));
    t
}
fn main[al: Alloc, sy: Sys]() -> u8 {
    let n: Array[4] u8 = array_repeat(0u8, 4);
    let b = rc[al](S2 { r: &mut n });
    let x = wr[sy](&b);
    destroy b;
    x
}
