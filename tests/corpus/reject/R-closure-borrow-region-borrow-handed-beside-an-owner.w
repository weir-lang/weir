// corpus.md §5.K R-closure-borrow-region-borrow-handed-beside-an-owner ❌ W-ClosureBorrow: the closure hands `opy` a borrow of the storage of the region of `y` beside an owner of its caller, whose release may run any code
//~ ERROR W-ClosureBorrow @15
//~ UNCHECKED violation noalias
struct K: forget copy { v: Int }
handler Uw<r: region>[up: Alloc](y: Ref[r] K) for Alloc region up shared { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { let y = self.y; y.v = 99; up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
fn need(x: Int) -> Int requires x < 10 { x }
fn mk[b: Alloc]() -> Arena { let a = arena[b](); let r = alloc_ref(a, 1); a }
fn relm(h: &mut Option<Arena>) -> Unit { *h = None<Arena>() }
fn opy(h: &mut Option<Arena>, y: &K) -> Unit { let z = y.v; relm(h); let w = y.v; () }
effect Go { tail op go() -> Unit; }
effect Em { tail op em(h: &mut Option<Arena>) -> Unit; }
effect Mk { tail op mk() -> Option<Arena>; }
handler HK<r: region>(y: Ref[r] K) for Go { tail go() { let y = self.y; y.v = 99 } }
fn w9<r: region>[al: Alloc](f: fn(&mut Option<Arena>) -> Unit, y: Ref[r] K) -> Unit { with b = Uw[al](y) { let o = Some<Arena>(mk[b]()); f(&mut o) } }
fn main[al: Alloc]() -> Int { let a0 = arena[al](); let y = alloc_ref(a0, K { v: 3 }); w9[al](|h: &mut Option<Arena>| -> Unit { opy(h, &*y) }, y); 1 }
