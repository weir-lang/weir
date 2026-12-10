// corpus.md §5.W.17 R-canon-extern-row-helper ❌ R-Canon: a canonical clause calls a function that calls an extern whose declared row is `{ Alloc, block }`; a trait-bounded function under `realtime` is given the canonical capability (decision 671)
// The extern's declared atoms propagate to the helper's callers (R-NoAmbient clause 1), so the clause's residual has `Alloc` and `block`, outside the trait bound's clause row that the caller reads (R-Canon clause 7). Unchecked, `effect-row` fires where the extern call runs inside the alias-limited `smaller`.
extern "C" fn cmp_c(a: Int, b: Int) -> Bool with { Alloc, block } {
    event("in C");
    a < b
}

fn helper(a: Int, b: Int) -> Bool { cmp_c(a, b) }

effect Less<Self_> {
    tail op less(__self: &Self_, other: &Self_) -> Bool terminates;
}

struct K: forget copy {
    k: Int,
}

handler Less__K for Less<K> {
    tail less(__self: &K, other: &K) { helper(__self.k, other.k) }
}

//~ ERROR R-Canon @24
//~ UNCHECKED violation effect-row
canon Less<K> = Less__K;

fn smaller<T>[Less: Less<T>](a: &T, b: &T) -> Bool within realtime { Less.less(a, b) }

fn main() -> Int {
    let x = K { k: 1 };
    let y = K { k: 2 };
    if with __h1 = canon Less<K> { smaller<K>[__h1](&x, &y) } { 1 } else { 0 }
}
//| extern "C" fn cmp_c(a: Int, b: Int) -> Bool with { Alloc, block } {
//|     event("in C");
//|     a < b
//| }
//|
//| fn helper(a: Int, b: Int) -> Bool {
//|     cmp_c(a, b)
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
//|         helper(self.k, other.k)
//|     }
//| }
//|
//| fn smaller<T: Less>(a: &T, b: &T) -> Bool within realtime {
//|     a.less(b)
//| }
//|
//| fn main() -> Int {
//|     let x = K { k: 1 };
//|     let y = K { k: 2 };
//|     if smaller(&x, &y) { 1 } else { 0 }
//| }
