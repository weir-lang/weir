// corpus.md §5.P.2 A-extern-migrates-caller-portable ✅ a caller holds only portable values across an extern whose body may move the task
// As R-extern-migrates-caller-holds, with the `Rc` created after the call (decision 311).
//~ OUTCOME value 1
extern "C" fn sb(n: Int) -> Int {
    hop();
    n
}
fn hop() -> Unit { with w = WorkStealing { w.readable() } }
fn main[al: Alloc, fr: Free]() -> Int {
    let i = 1;
    let n = sb(i);
    let r = rc[al](n);
    destroy r;
    i
}
