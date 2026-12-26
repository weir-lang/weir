// corpus.md §5.K.208 A-canon-one-for-each-type-constructor ✅ each type constructor has a generic declaration of its own, arrays by their length and atomics by what they hold, and each value finds its own
// Found by breaking the self-hosted check: with a mutant of `same_head` (same.weir) it told otherwise, and no other case showed it.
//~ OUTCOME value 10
effect K<Self_> { tail op k(x: &Self_) -> Int; }
handler One<T> for K<T> { tail k(x: &T) { 1 } }
canon<T> K<Gen[_] T> = One<Gen[_] T>;
canon<T> K<Ref[_] T> = One<Ref[_] T>;
canon<T> K<Ptr[_] T> = One<Ptr[_] T>;
canon<T> K<Rc[_] T> = One<Rc[_] T>;
canon<T> K<Box[_] T> = One<Box[_] T>;
canon<T> K<Mutex[T]> = One<Mutex[T]>;
canon<T> K<Array[2] T> = One<Array[2] T>;
canon<T> K<Array[3] T> = One<Array[3] T>;
canon K<Atomic[Int]> = One<Atomic[Int]>;
canon K<Atomic[u8]> = One<Atomic[u8]>;
canon<T> K<&T> = One<&T>;
canon<T> K<&mut T> = One<&mut T>;
canon<T> K<fn(T) -> Int> = One<fn(T) -> Int>;
fn ask<T: canon(K)>(x: &T) -> Int { with h = canon K<T> { h.k(x) } }
fn main[al: Alloc]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, 0);
    let r = rc[al](1);
    let b = new[al] (1);
    let m = mutex<Int>(1);
    let z = 1;
    let zr = &z;
    let a2 = [1, 2];
    let a3 = [1, 2, 3];
    let at = atomic(1);
    let au = atomic(1u8);
    let n = ask<Gen[p] Int>(&g) +% ask<Rc[heap] Int>(&r) +% ask<Box[heap] Int>(&b) +% ask<Mutex[Int]>(&m) +% ask<&Int>(&zr);
    let k = ask<Array[2] Int>(&a2) +% ask<Array[3] Int>(&a3) +% ask<Atomic[Int]>(&at) +% ask<Atomic[u8]>(&au);
    let q = ptr_null<Int>();
    let k = k +% ask<Ptr[heap] Int>(&q);
    destroy r;
    destroy b;
    destroy p;
    n +% k
}
