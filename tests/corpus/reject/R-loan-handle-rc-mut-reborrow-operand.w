// corpus.md §5.S.2 R-loan-handle-rc-mut-reborrow-operand ❌ W-Type: `poke(&mut *(*w).r)` hands a callee an `&mut` reborrowed through `w = &b` past the `Rc`, then reads through `w` (mutation triage of decision 6723: survivor loans.rs:584 `activate_operands`)
// W-Type rejects `&mut *(*w).r`, an `&mut` reborrow past the handle (W-Type clause 15), the one report; R-Loan's at the read, where the call's activation ended `w`'s shared loan, went with decision 7770. Unchecked, frozen-referent reports the read.
//~ ERROR W-Type @11
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn poke(a: &mut Int) -> Unit { *a = 5 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let w = &b;
    poke(&mut *(*w).r);
    let x = *(*w).r;
    destroy b;
    x
}
