// corpus.md §5.L.4 A-store-lock-generic-shared ✅ value 3: a generic struct holding `Rc<Mutex<Buf<T>>>` is handed by `&mut`, with a borrow of a `Str`, to a method writing another field: no `T` is handed, so nothing it is handed can be stored under the lock
// The payload holds a borrow only inside values of `T`, opaque to the callee, which makes one only out of a value it is handed whose type names `T` (`write_back_owned`'s `takes`, decision 14885), as the same call with a `Buf<T>` field in place of the handle stores nothing that outlives it.
//~ OUTCOME value 3
use std::buf::{Buf, Buf::new as buf_new};

struct Shared<T>: destruct {
    inner: Rc[home] Mutex[Buf<T>[home]],
    count: usize,
}

fn note<T>(s: &mut Shared<T>[_], tag: &Str) -> Unit {
    s.count = str_len(*tag);
}

fn use_it<T>(s: &mut Shared<T>[_], t: &Str) -> Unit {
    note<T>(s, t);
}

fn main[Alloc: Alloc]() -> usize {
    let s: Shared<Int>[_] = Shared<Int> { inner: rc[Alloc](mutex<Buf<Int>[_]>(buf_new<Int>[Alloc]())), count: 0usize };
    let name = "abc";
    use_it<Int>(&mut s, &name);
    let n = s.count;
    destroy s;
    n
}
