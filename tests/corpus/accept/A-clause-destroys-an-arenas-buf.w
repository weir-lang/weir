// corpus.md §5.K.208 A-clause-destroys-an-arenas-buf ✅ R-DropRow clause 9: a clause of a handler given no capability, and of one given the heap's allocator, destroys a `Buf<Int>[r]`, whose `Free[home]` is `r`'s owner's (value 0)
// Native had no `Free` for either clause and called the program outside its slice (decision 16693).
//~ OUTCOME value 0
use std::buf::{Buf, Buf::with_capacity as bc, Buf::push as bp};
effect Get<T> { tail op eat(x: T) -> Unit; }
handler Gs<T: drops {}> for Get<T> { tail eat(x: T) { destroy x } }
handler Gh<T: drops {a}>[a: Alloc] for Get<T> { tail eat(x: T) { destroy[a] x } }
fn main[al: Alloc]() -> Int { let r = arena[al](); with r { let b = bc<Int>[r.alloc](4usize); with g = Gs<Buf<Int>[r]> { g.eat(b) }; let c = bc<Int>[r.alloc](4usize); with g = Gh<Buf<Int>[r]>[al] { g.eat(c) } }; destroy r; 0 }
