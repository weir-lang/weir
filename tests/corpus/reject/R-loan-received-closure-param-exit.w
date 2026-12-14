// corpus.md §5.S.2 R-loan-received-closure-param-exit ❌ W-Type, R-Spawn: a closure literal handed to `app` takes `x: &mut &Rc[heap] S2` and writes through the `&mut` the `Rc` holds; `main` reads through `rb` after (decision 7263)
// W-Type rejects the write through the `&mut` past the handle (W-Type clause 15), the one report. Before decision 7770 the write ended the loan of `**x` the closure held from its caller (R-Loan clause 11), `main`'s `&b` that `rb` holds, and `app` seeing only a `fn` type, the closure's exit reported it at its parameter. Unchecked, frozen-referent reports the read of `rb`.
//~ ERROR R-Spawn @12
//~ ERROR W-Type @12
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn app(g: fn(&mut &Rc[heap] S2) -> Int, x: &mut &Rc[heap] S2) -> Int { g(x) }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let v = app(|x: &mut &Rc[heap] S2| -> Int { *(**x).r = 5; 0 }, &mut rb);
    let u = *(*rb).r;
    destroy b;
    v +% u
}
