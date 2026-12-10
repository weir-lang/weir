// corpus.md §5.S.2 A-loan-received-closure-handed-callee-callee-reader ✅ value 0: R-loan-received-closure-handed-callee-callee-writer with `rdx` handing a reborrow `&*(**h).r` of the payload's `&mut` to `rdm`, which only reads through it, and `rd2` handing `x` on to `rdx`; `f` reads through `x` after the closure ran (hole 7377)
// `rdm` writes nothing, so no write lands past the handle in `rdx` or `rd2` and neither summary writes region `heap`: the closure records no write, and handing it on ends nothing. The two-hop form of A-loan-received-closure-handed-shared-reader, the precision guard of the fix. Handing `rdm` the payload's `&mut` itself copies it out of the handle, W-Type since decision 7711.
//~ OUTCOME value 0
struct S2: forget { r: &mut Int }
fn rdm(h: &Int) -> Int { *h }
fn rdx(h: &Rc[heap] S2) -> Int { rdm(&*(**h).r) }
fn rd2(h: &Rc[heap] S2) -> Int { rdx(h) }
fn run0(g: fn() -> Unit) -> Unit { g() }
fn f(x: &Rc[heap] S2) -> Int { run0(|| -> Unit { let t = rd2(x); }); *(**x).r }
fn main[al: Alloc]() -> Int { let n = 0; let b = rc[al](S2 { r: &mut n }); let v = f(&b); destroy b; v }
