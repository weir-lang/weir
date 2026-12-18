// corpus.md §5.T A-call-result-sibling-variant-write ✅ R-ShapeStable clause 9: a call's two results, `&e.key` and `&mut e.val`, a variant of a payload-carrying enum written through the `&mut` one: the other keeps its shape, since every loan it holds the writer holds too, one exclusive (decision 15300)
// Refused at a3f306df0 (R-Escape: `k` depends on the shape of `x`). `split`'s check kept `&e.key` out of what `&mut e.val` points to (R-Loan clause 14), so the write lands where `k` does not point. Rust accepts its twin.
enum Val: destruct {
    Has(Int),
    Not,
}

struct E: destruct {
    key: Int,
    val: Val,
}

struct Pair: destruct {
    k: &Int,
    v: &mut Val,
}

fn split(e: &mut E) -> Pair { Pair { k: &e.key, v: &mut e.val } }

fn main() -> Int {
    let x = E { key: 4, val: Has(1) };
    let p = split(&mut x);
    let k = p.k;
    let v = p.v;
    *v = (Not);
    *k
}
