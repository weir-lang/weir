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
