// corpus.md §5.K.197 R-model-frozen-gen-holder ❌ W-Type: R-model-frozen-ref-holder with the `&mut n` held in a pool node, written through `g: Gen` and read through `w = &g`; unchecked, the frozen-referent monitor fires at the read, in Kernel W (`enterZone` at the node, `Zone.through` at the `&mut`) as in the interpreter
// `w = &g` freezes what the `&mut n` stored in `g`'s node reaches (decision 6701), so `*(*[pa] *w).r` reads `n` written by `*(*[pa] g).r = 5`; W-Type rejects that write, the `&mut` reached through the `Gen` being read-only (W-Type clause 15), the one report: R-Loan's line, the write ending `w`'s loan (decision 6721), was lost with decision 7770.
//~ ERROR W-Type @12
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
handler CP for Panic { raise panic(m: Str) { 0 } }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let p = pool[al]();
    let g = gen_new(p, S2 { r: &mut n });
    let w = &g;
    let x = with pa = CP { *(*[pa] g).r = 5; *(*[pa] *w).r };
    destroy p;
    x
}
