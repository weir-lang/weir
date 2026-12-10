// corpus.md §5.S.2 R-loan-handle-gen-write ❌ R-Loan, W-Type: a write through an `&mut n` stored in a pool node, reached by dereferencing a `Gen`, ends a shared loan of `n` live across it (hole 6581)
// As R-loan-handle-rc-write, the struct holding `&mut n` stored in a pool node `g: Gen`: `*(*[pa] g).r = 5` ends `w`'s loan `&n` (decision 6581).
//~ ERROR R-Loan @13
//~ ERROR W-Type @13
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
handler CP for Panic { raise panic(m: Str) { 0 } }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let p = pool[al]();
    let g = gen_new(p, S2 { r: &mut n });
    let w = &n;
    with pa = CP { *(*[pa] g).r = 5; 0 };
    let x = *w;
    destroy p;
    x
}
