// corpus.md §5.S.2 A-loan-call-writes-beside-mut ✅ value 1: a callee whose footprint holds no `&mut` (`{a}`) writes nothing behind the `&mut` beside it, so a shared reborrow through that `&mut` stays live (decision 5375)
// `w = &*h.r` borrows `x` through `h.r`; `set_a` writes only the `Int` field `a`, so the call ends no loan of `x`. The neighbour of R-loan-call-writes-behind-mut; R-loan-call-writes-beside-mut takes `&x` instead, which ends `h.r`'s loan (decision 7183).
struct H: destruct { a: Int, r: &mut Int }
fn set_a(h: &mut H) -> Unit { h.a = 5 }
fn main() -> Int {
    let x = 1;
    let h = H { a: 0, r: &mut x };
    let w = &*h.r;
    set_a(&mut h);
    *w
}
