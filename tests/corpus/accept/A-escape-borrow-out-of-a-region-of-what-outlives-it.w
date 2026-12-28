// corpus.md §5.K A-escape-borrow-out-of-a-region-of-what-outlives-it ✅ `(*w.r).q` borrows `z`, which is there past `destroy w`
//~ OUTCOME value 7
struct P: forget copy { x: Int, q: &Int }
struct WA: forget { r: Ref[home] P, a: Arena }
fn main[al: Alloc]() -> Int {
    let z = 7;
    let a = arena[al]();
    let r = alloc_ref(a, P { x: 2, q: &z });
    let w: WA[a] = WA { r: r, a: a };
    let b = (*w.r).q;
    destroy w;
    *b
}
