// corpus.md §5.T R-call-result-reborrow-variant-write ❌ R-Loan: as A-call-result-sibling-variant-write, but the payload borrow `y` is taken through the `&mut` result `v` itself, so a variant write through `v` ends it: only what the writer was made from or beside keeps its shape (R-Loan clause 15; decision 15300)
// `y` holds the loan `&*v`, which `v` does not, so the write retires its variant node too; the run reads a payload that is gone.
//~ ERROR R-Loan @29
//~ UNCHECKED violation shape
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
    let v = p.v;
    match &*v {
        Has(y) => {
            *v = (Not);
            *y
        },
        Not => 0,
    }
}
