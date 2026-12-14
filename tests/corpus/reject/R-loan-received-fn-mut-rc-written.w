// corpus.md §5.S.2 R-loan-received-fn-mut-rc-written ❌ W-Type, R-Spawn: A-loan-received-fn-mut-rc-untouched whose `f` writes through the `&mut` the `Rc` holds and reads nothing after; `main` reads through `rb` after the call (decision 7147)
// W-Type rejects the write through the `&mut` past the handle (W-Type clause 15), the one report. Before decision 7770 the write ended the entry loan of `**x`, the caller's `&b` that `rb` holds, which a call handing `&mut rb` never ended, so the exit reported it at the declaration. Unchecked, frozen-referent reports the read of `rb`.
//~ ERROR W-Type @8
//~ ERROR R-Spawn @15
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn f(x: &mut &Rc[heap] S2) -> Int {
    *(**x).r = 5;
    0
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let v = f(&mut rb);
    let w = *(*rb).r;
    destroy b;
    v +% w
}
