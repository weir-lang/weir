// corpus.md §5.S.2 A-loan-received-dyn-param-read-only ✅ value 0: R-loan-received-dyn-param-exit's neighbour whose literal only reads (decision 7263)
// Nothing ends the loan of `**x`, so the box's exit leaves it live and `main` reads through `rb` after. Value 0.
//~ OUTCOME value 0
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let d = dyn[al] |x: &mut &Rc[heap] S2| -> Int { *(**x).r };
    let v = d(&mut rb);
    destroy[al] d;
    let u = *(*rb).r;
    destroy b;
    v +% u
}
