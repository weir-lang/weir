// corpus.md §5.W.23 A-align-struct-layout ✅ W-Align: `align(64)` on a struct of one `u8` makes it `(64, 64)`; a struct holding it after a `u8` puts it at 64 and is `(128, 64)`; an enum with it in a payload is 64-aligned with its payload at 64, `(128, 64)`; an enum carrying `align(32)` is laid out as if wrapped, `(32, 32)` from `(16, 8)`, in the interpreter (`Index::layout`) and natively (decision 3877)
// `layout_of` gives `(size, align)`; each is coded as `4 * size + align`: `S` 320, `H` 576, `E` 576, `F` 160, summed 1632. Each value is read back through a borrow (`H`'s `t` and its `S`'s `a`, `E`'s payload, `F`'s payload) and added: 1 + 2 + 3 + 4. Value 1642.
//~ OUTCOME value 1642
struct S: forget copy align(64) { a: u8 }
struct H: forget copy { t: u8, s: S }
enum E: forget copy { A(S), B }
enum F: forget copy align(32) { X(u8), Y }
fn code(l: Layout) -> usize { l.size *% 4usize +% l.align }
fn rh(h: &H) -> usize { from<u8, usize>(h.t) +% from<u8, usize>(h.s.a) }
fn re(e: &E) -> usize {
    match &*e {
        A(s) => from<u8, usize>(s.a),
        B => 0usize,
    }
}
fn rf(f: &F) -> usize {
    match &*f {
        X(t) => from<u8, usize>(*t),
        Y => 0usize,
    }
}
fn main() -> usize {
    let h = H { t: 1u8, s: S { a: 2u8 } };
    let e = A(S { a: 3u8 });
    let f = X(4u8);
    let sizes = unsafe { code(layout_of<S>()) +% code(layout_of<H>()) +% code(layout_of<E>()) +% code(layout_of<F>()) };
    sizes +% rh(&h) +% re(&e) +% rf(&f)
}
