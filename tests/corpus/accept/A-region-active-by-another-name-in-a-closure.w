// corpus.md §5.K.17 A-region-active-by-another-name-in-a-closure ✅ a closure allocates in a region by another name than the `with` around it says, and one in it does (decision 16996)
//~ OUTCOME value 4
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    with a { with b { let z = a; let y = b; let f = || -> Int {
        let g = || -> Int { let v = new[z.alloc] (4); let u = new[y.alloc] (5); let t = *v; destroy v; destroy u; t };
        g() }; f() } }
}
