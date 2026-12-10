// corpus.md §5.S.2 R-loan-received-dyn-param-exit ❌ W-Type: R-loan-received-closure-param-exit with a `dyn` literal its maker calls (decision 7263)
// W-Type rejects the write through the `&mut` past the handle (W-Type clause 15), the one report; R-Loan's at the literal's parameter, where its exit reported the ended loan of `**x`, went with decision 7770. Unchecked, frozen-referent reports the read of `rb`.
//~ ERROR W-Type @10
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let d = dyn[al] |x: &mut &Rc[heap] S2| -> Int { *(**x).r = 5; 0 };
    let v = d(&mut rb);
    destroy[al] d;
    let u = *(*rb).r;
    destroy b;
    v +% u
}
