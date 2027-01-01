// corpus.md §5.W.17 A-trait-generic-smallmap-find ✅ R-Spawn, R-Loan: a generic binary search compares an element borrow with the key through a trait capability (Expressiveness probe i15_smallmap)
// `find<K>[o: Ord<K>]` performs `o.cmp(e, k)` with `e` an element borrow of `keys`. `cmp` declares no `keep` parameter, so the perform hands on no writer of storage another argument reaches and lends no state (R-HandOut clause 4; formerly R-Spawn and R-Loan, decision 647). Value 1.
//~ OUTCOME value 1
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref_checked as buf_ref_checked};
enum Order: forget copy { Less, Equal, Greater }
effect Ord<Self_> { tail op cmp(__self: &Self_, other: &Self_) -> Order; }
struct Key: forget copy { k: Int }
handler OrdKey for Ord<Key> {
    tail cmp(__self: &Key, other: &Key) {
        if __self.k < other.k { Less } else if __self.k == other.k { Equal } else { Greater }
    }
}
canon Ord<Key> = OrdKey;
fn find<K>[p: Panic, o: Ord<K>](keys: &Buf<K>[_], k: &K) -> Result<usize, usize> {
    let lo = 0usize;
    let hi = keys.len;
    let found = keys.len;
    loop {
        if if lo < hi { found == keys.len } else { false } {
            let mid = add[p](lo, div[p](sub[p](hi, lo), 2usize));
            let e = buf_ref_checked<K>[p](keys, mid);
            match o.cmp(e, k) {
                Less => lo = add[p](mid, 1usize),
                Equal => found = mid,
                Greater => hi = mid,
            }
        } else { break }
    };
    if found < keys.len { Ok<usize, usize>(found) } else { Err<usize, usize>(lo) }
}
fn main[al: Alloc, fr: Free, p: Panic]() -> Int {
    let keys = buf_with_capacity<Key>[al](0usize);
    buf_push<Key>[al](&mut keys, Key { k: 1 });
    buf_push<Key>[al](&mut keys, Key { k: 3 });
    buf_push<Key>[al](&mut keys, Key { k: 5 });
    let q = Key { k: 3 };
    let t = match with h = canon Ord<Key> { find<Key>[p, h](&keys, &q) } {
        Ok(i) => 1,
        Err(i) => 0,
    };
    destroy keys;
    t
}
//| fn find<K: Ord>(keys: &Buf<K>, k: &K) -> Result<usize, usize> with Panic {
//|     …
//|     let e = &keys[mid];
//|     match e.cmp(k) { Less => lo = mid + 1usize, Greater => hi = mid, Equal => found = mid }
//|     …
//| }
