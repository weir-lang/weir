// corpus.md §5.V A-generic-homed-self-instance ✅ R-TypeBound, R-DropRow
// A homed generic struct names itself at its own type parameter (`Gen[home] Entry<K>`, `Ref[home] Node<T>`). The parameter's `drops` bound, written or the homed default `{Free}`, is part of the argument's drop row and admitted by the same bound; before decision 235 any non-empty bound was R-TypeBound here, the default included.
//~ OUTCOME value 3
//~ EVERY value 3
struct Entry<K: forget copy>: forget copy { key: K, next: Option<Gen[home] Entry<K>> }
struct Node<T>: destruct { val: T, next: Option<Ref[home] Node<T>> }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, Entry<Int> { key: 3, next: None<Gen[p] Entry<Int>> });
    let k = gen_get[pn](g).key;
    destroy p;
    k
}
