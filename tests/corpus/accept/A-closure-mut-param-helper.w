// corpus.md §5.V A-closure-mut-param-helper ✅ W-ClosureBorrow
// A `with_lock` callback hands its `&mut` parameter to helpers taking `&mut`. Behind `&mut Int` or `&mut Lru[p]` no borrow can be stored, so the callee's possible stores (R-Store clause 4) put nothing into storage the closure does not own (decision 234). R-closure-store-borrow-arg keeps the case where the pointee can hold one.
//~ OUTCOME value 2
//~ EVERY value 2
struct Entry: forget copy { key: u8, next: Option<Gen[home] Entry> }
struct Lru: forget copy { head: Option<Gen[home] Entry>, len: Int }
fn grow<r: region>(t: &mut Lru[r]) -> Int { t.len = t.len +% 1; t.len }
fn bump(t: &mut Int) -> Int { *t = *t +% 1; *t }
fn main[al: Alloc, l: Lock]() -> Int {
    let p = pool[al]();
    let init: Lru[p] = Lru { head: None<Gen[p] Entry>, len: 0 };
    let table = mutex(init);
    let a = l.with_lock(&table, |t: &mut Lru[p]| -> Int { grow(t) });
    let m = mutex(0);
    let b = l.with_lock(&m, |t: &mut Int| -> Int { bump(t) });
    destroy p;
    a +% b
}
