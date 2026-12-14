// corpus.md §5.S.2 R-loan-received-closure-param-exit-body-read ❌ W-Type, R-Spawn: R-loan-received-closure-param-exit's closure reads through `x` after its write; its body's report was the one R-Loan report of that loan, which its exit added no second report to (decisions 7269, 7339)
// W-Type rejects the write through the `&mut` past the handle (W-Type clause 15), the one report. Before decision 7770 the write ended the loan of `**x` the closure held from its caller (R-Loan clause 11) and the read was R-Loan in the body, line 13, the exit's report folding into it (`report_ended_at_exit`). Unchecked, frozen-referent reports the read.
//~ ERROR R-Spawn @12
//~ ERROR W-Type @13
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn app(g: fn(&mut &Rc[heap] S2) -> Int, x: &mut &Rc[heap] S2) -> Int { g(x) }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let v = app(|x: &mut &Rc[heap] S2| -> Int {
        *(**x).r = 5;
        *(**x).r
    }, &mut rb);
    let u = *(*rb).r;
    destroy b;
    v +% u
}
