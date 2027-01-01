// corpus.md §5.W.17 A-trait-generic-bus-emit ✅ R-Spawn, R-Loan: a generic event bus calls a trait method on each element borrow of a buffer field (Modularity probe hof/bus, index-loop form)
// `emit<S>[Subscriber: Subscriber<S>]` performs `Subscriber.on(s, e)` with `s` an element borrow of `b.subs` on every iteration. `on` declares no `keep` parameter and returns `Unit`, so the perform lends nothing and stores no argument: the next iteration meets no loan (R-HandOut clause 4; formerly R-Spawn and R-Loan, decision 647). The `for s in &b.subs` form still reports R-EntryFact (a `for` over a `Buf` gives no fact). Value 0.
//~ OUTCOME value 0
//~ TRACE log, over
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref as buf_ref};
effect Subscriber<Self_> {
    tail op on(__self: &Self_, e: Int) -> Unit;
}
struct Bus<S>: destruct {
    subs: Buf<S>[home],
}
fn subscribe<S>[Alloc: Alloc](b: &mut Bus<S>[_], s: S) -> Unit { buf_push<S>[Alloc](&mut b.subs, s) }
fn emit<S>[Subscriber: Subscriber<S>](b: &Bus<S>[_], e: Int) -> Unit {
    let i = 0usize;
    loop {
        if i < b.subs.len {
            let s = buf_ref<S>(&b.subs, i);
            Subscriber.on(s, e);
            i = i +% 1usize
        } else { break }
    }
}
enum Sub: forget copy {
    Logger,
    Threshold(Int),
}
handler Subscriber__Sub for Subscriber<Sub> {
    tail on(__self: &Sub, e: Int) {
        match *__self {
            Logger => event("log"),
            Threshold(n) => if e > n { event("over") } else { () },
        }
    }
}
canon Subscriber<Sub> = Subscriber__Sub;
fn main[Alloc: Alloc, Free: Free]() -> Int {
    let b: Bus<Sub>[_] = Bus<Sub> { subs: buf_with_capacity<Sub>[Alloc](0usize) };
    subscribe<Sub>[Alloc](&mut b, (Logger));
    subscribe<Sub>[Alloc](&mut b, Threshold(5));
    with __h1 = canon Subscriber<Sub> { emit<Sub>[__h1](&b, 7) };
    destroy b;
    0
}
//| trait Subscriber {
//|     fn on(&self, e: Int);
//| }
//| struct Bus<S> {
//|     subs: Buf<S>,
//| }
//| fn subscribe<S>(b: &mut Bus<S>, s: S) with Alloc, Free {
//|     b.subs.push(s)
//| }
//| fn emit<S: Subscriber>(b: &Bus<S>, e: Int) {
//|     let i = 0usize;
//|     while i < b.subs.len {
//|         let s = &b.subs[i];
//|         s.on(e);
//|         i = i +% 1
//|     }
//| }
//| enum Sub: copy {
//|     Logger,
//|     Threshold(Int),
//| }
//| impl Subscriber for Sub {
//|     fn on(&self, e: Int) {
//|         match *self {
//|             Logger => event("log"),
//|             Threshold(n) => if e > n { event("over") } else { () },
//|         }
//|     }
//| }
//| fn main() -> Int with Alloc, Free {
//|     let b: Bus<Sub> = Bus { subs: Buf::new() };
//|     subscribe(&mut b, Logger);
//|     subscribe(&mut b, Threshold(5));
//|     emit(&b, 7);
//|     destroy b;
//|     0
//| }
