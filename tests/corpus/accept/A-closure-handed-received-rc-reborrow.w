// corpus.md §5.S.2 A-closure-handed-received-rc-reborrow ✅ R-Store clause 18: `f` reborrows its `& &Rc[heap] S2` parameter, `hh = &*x`, and hands `run0` a closure calling `r1(hh)`, which only reads through the `&mut` the payload holds, the one borrow there, so nothing is stored in it (refused from decision 7774 to decision 16981)
//~ OUTCOME value 0
struct S2: forget { r: &mut Int }
fn run0(g: fn() -> Unit) -> Unit { g() }
fn r1(y: & &Rc[heap] S2) -> Unit { let t = *(**y).r; }
fn f(x: & &Rc[heap] S2) -> Int { let hh = &*x; run0(|| -> Unit { r1(hh); }); 0 }
fn main[al: Alloc]() -> Int { let n = 0; let b = rc[al](S2 { r: &mut n }); let rb = &b; let v = f(&rb); destroy b; v }
