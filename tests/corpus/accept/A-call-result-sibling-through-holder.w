// corpus.md §5.T A-call-result-sibling-through-holder ✅ R-ShapeStable clause 9, R-Loan clause 15: as A-call-result-sibling-variant-write, the two results read out of a holder (`next(&mut it)`, `it` holding `&mut x`) whose slot no result can point into, as `for (k, v) in &mut m` reads a map's entries (decisions 14891, 15300)
// Refused at a3f306df0 (R-Escape). The write through `v` lands on `x`, which `it`'s `&mut` points to; `k`'s loans are all `v`'s, one exclusive, so `k` keeps its shape.
enum Val: destruct {
    Has(Int),
    Not,
}

struct E: destruct {
    key: Int,
    val: Val,
}

struct It: destruct {
    e: &mut E,
}

struct Pair: destruct {
    k: &Int,
    v: &mut Val,
}

fn split(e: &mut E) -> Pair { Pair { k: &e.key, v: &mut e.val } }

fn next(it: &mut It) -> Pair { split(&mut *it.e) }

fn main() -> Int {
    let x = E { key: 4, val: Has(1) };
    let it = It { e: &mut x };
    let p = next(&mut it);
    let k = p.k;
    let v = p.v;
    *v = (Not);
    *k
}
