// A page-aligned value in one arm of a `match`: past a prologue the optimiser moved into that arm,
// the jump table would go.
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
fn main() -> Int { let q = 1; go(A, &mut q); go(B, &mut q); go(C, &mut q); go(D, &mut q); go(A, &mut q); q }
