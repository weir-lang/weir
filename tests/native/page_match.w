// A page-aligned value in one case of a `match`: by reference, returned, and by value.
struct Page: forget copy align(4096) { a: Int }
enum K: forget copy { A, B, C, D }
#[inline(never)] fn plus(p: &Page, q: &mut Int) -> Unit { *q = *q +% p.a }
#[inline(never)] fn go(k: K, q: &mut Int) -> Unit {
    match k {
        A => { let p = Page { a: *q }; plus(&p, q); plus(&p, q) },
        B => { *q = 5 },
        C => { *q = *q *% 6 },
        D => { *q = 7 -% *q },
    }
}
fn main() -> Int { let q = 1; go(A, &mut q); go(B, &mut q); go(C, &mut q); go(D, &mut q); go(A, &mut q); by_value(q) +% returned(q) }
#[inline(never)] fn opt(n: Int) -> Option<Page> { if n > 100 { None<Page>() } else { Some<Page>(Page { a: n }) } }
#[inline(never)] fn back(k: K, q: &mut Int) -> Unit {
    match k {
        A => { match opt(*q) { Some(p) => plus(&p, q), None => { *q = 1 } } },
        B => { *q = 5 },
        C => { *q = *q *% 6 },
        D => { *q = 7 -% *q },
    }
}
fn returned(n: Int) -> Int {
    let q = n;
    back(A, &mut q);
    back(B, &mut q);
    back(C, &mut q);
    back(D, &mut q);
    back(A, &mut q);
    q
}
struct Wide: forget copy align(4096) { a: Int, b: Array[40] Int }
#[inline(never)] fn eat(p: Wide, q: &mut Int) -> Unit { *q = *q +% p.a }
#[inline(never)] fn pass(k: K, p: &Wide, q: &mut Int) -> Unit {
    match k {
        A => { eat(*p, q); eat(*p, q) },
        B => { *q = 5 },
        C => { *q = *q *% 6 },
        D => { *q = 7 -% *q },
    }
}
fn by_value(n: Int) -> Int {
    let q = n;
    let p = Wide { a: 2, b: [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] };
    pass(A, &p, &mut q);
    pass(B, &p, &mut q);
    pass(C, &p, &mut q);
    pass(D, &p, &mut q);
    pass(A, &p, &mut q);
    q
}
