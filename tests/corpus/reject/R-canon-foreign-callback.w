// corpus.md §5.W.17 R-canon-foreign-callback ❌ R-Canon: a canonical clause calls an extern with no declared row; a callback installing the canonical capability is passed to a `realtime` function (decision 667)
// The callback's residual reads the installation's clause row, the trait bound's (R-Residual clause 2), with no `foreign`; the clause is held to that row (R-Canon clause 7). Unchecked, `effect-row` fires where the extern call runs inside the alias-limited `apply`.
extern "C" fn cmp_c(a: Int, b: Int) -> Bool {
    event("in C");
    a < b
}

effect Less<Self_> {
    tail op less(__self: &Self_, other: &Self_) -> Bool terminates;
}

struct K: forget copy {
    k: Int,
}

handler Less__K for Less<K> {
    tail less(__self: &K, other: &K) { cmp_c(__self.k, other.k) }
}

//~ ERROR R-Canon @22
//~ UNCHECKED violation effect-row
canon Less<K> = Less__K;

fn apply(f: fn(Int, Int) -> Bool) -> Bool within realtime { f(1, 2) }

fn main() -> Int {
    if apply(|a: Int, b: Int| -> Bool {
        let p = K { k: a };
        let q = K { k: b };
        with __h1 = canon Less<K> { __h1.less(&p, &q) }
    }) { 1 } else { 0 }
}
//| extern "C" fn cmp_c(a: Int, b: Int) -> Bool {
//|     event("in C");
//|     a < b
//| }
//|
//| trait Less {
//|     fn less(&self, other: &Self) -> Bool terminates;
//| }
//|
//| struct K: copy { k: Int }
//|
//| impl Less for K {
//|     fn less(&self, other: &K) -> Bool {
//|         cmp_c(self.k, other.k)
//|     }
//| }
//|
//| fn apply(f: fn(Int, Int) -> Bool) -> Bool within realtime {
//|     f(1, 2)
//| }
//|
//| fn main() -> Int {
//|     if apply(|a, b| K { k: a }.less(&K { k: b })) { 1 } else { 0 }
//| }
