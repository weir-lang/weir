// corpus.md §5.W.17 R-canon-foreign-generic ❌ R-Canon: a canonical clause calls an extern with no declared row; a trait-bounded function under `realtime` is given the canonical capability (decision 667)
// A caller reads only the trait bound's clause row, here the empty trait row (R-BoundSupply clause 3), so each canonical clause's residual is within it (R-Canon clause 7); `foreign` is in no row (R-NoAmbient clause 1). Unchecked, `effect-row` fires where the extern call runs inside the alias-limited `smaller`.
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

fn smaller<T>[Less: Less<T>](a: &T, b: &T) -> Bool within realtime { Less.less(a, b) }

fn main() -> Int {
    let x = K { k: 1 };
    let y = K { k: 2 };
    if with __h1 = canon Less<K> { smaller<K>[__h1](&x, &y) } { 1 } else { 0 }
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
//| fn smaller<T: Less>(a: &T, b: &T) -> Bool within realtime {
//|     a.less(b)
//| }
//|
//| fn main() -> Int {
//|     let x = K { k: 1 };
//|     let y = K { k: 2 };
//|     if smaller(&x, &y) { 1 } else { 0 }
//| }
