// corpus.md §5.W.17 R-canon-foreign-installed ❌ R-Canon: a canonical clause calls an extern with no declared row; a `realtime` function installs the canonical capability itself (decision 667)
// The installation's clause row is the trait bound's (R-Canon clause 4), so the installer's residual reads no `foreign`; the clause is held to that row (R-Canon clause 7). Unchecked, `effect-row` fires where the extern call runs inside the alias-limited `smaller`.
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

fn smaller(a: &K, b: &K) -> Bool within realtime { with __h1 = canon Less<K> { __h1.less(a, b) } }

fn main() -> Int {
    let x = K { k: 1 };
    let y = K { k: 2 };
    if smaller(&x, &y) { 1 } else { 0 }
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
//| fn smaller(a: &K, b: &K) -> Bool within realtime {
//|     a.less(b)
//| }
//|
//| fn main() -> Int {
//|     let x = K { k: 1 };
//|     let y = K { k: 2 };
//|     if smaller(&x, &y) { 1 } else { 0 }
//| }
