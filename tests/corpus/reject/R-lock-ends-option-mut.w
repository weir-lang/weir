// corpus.md §5.V R-lock-ends-option-mut ❌ R-Escape: a callback stores a borrow of its payload through a captured `Option<&mut &Int>` (decision 16240)
// KeepsAdversary's vo.w. The payload is lent for the call (W-ClosureBorrow clause 9): the next `with_lock` writes what the kept borrow lends.
//~ ERROR R-Escape @11
//~ UNCHECKED violation frozen-referent
// --- shared setup ---
struct Tok: forget { x: Int, y: Int }
effect K { tail op kl(t: &mut Mutex[Array[1] Tok]) -> Unit; }
handler HK[lk: Lock] for K { tail kl(t: &mut Mutex[Array[1] Tok]) { lk.with_lock(&(*t), |y2: &mut Array[1] Tok| -> Unit { let e1 = array_mut(&mut (*y2), 0usize); (*e1).x = 5; () }); } }
fn ap(f: fn() -> Int) -> Int { f() }
fn main[lk: Lock]() -> Int { let z = Tok { x: 7, y: 7 }; let u = Tok { x: 4, y: 4 }; let i3: &Int = &z.x; let t: Mutex[Array[1] Tok] = mutex<Array[1] Tok>([u]); let p: Option<&mut &Int> = Some<&mut &Int>(&mut i3);
lk.with_lock(&t, |y2: &mut Array[1] Tok| -> Unit { let e1 = array_mut(&mut (*y2), 0usize); match &mut p { Some(e4) => { (*(*e4)) = &(*e1).x; }, None => () }; });
with hk = HK[lk] { hk.kl(&mut t) };
let r9 = ap(|| -> Int { match &p { Some(e4) => { *(*(*e4)) }, None => 0 } });
 r9 }
