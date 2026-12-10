// corpus.md §5.W.17 A-canon-nested-alloc-free ✅ R-Canon: a generic canonical clause installs a nested canonical handler whose row's `Free` it supplies with the row's `Alloc`, and the `canon` declaration fixes `T` at a `Box` (decision 7366)
// The nested `HE` destroys `V` with its row `{Lg, Free}`, the `Free` being the clause's `Alloc` (W-Cap clause 10, `canon_use_pools`): the outer trait row met with that holds the `Alloc` as its `Free`, which reclaims the box (R-Canon clause 11).
//~ OUTCOME value 0
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
effect Eat<Self_> { tail op eat(x: Self_) -> Int row { Lg, Free }; }
handler HE<V>[l: Lg, fr: Free] for Eat<V> { tail eat(x: V) { destroy x; 0 } }
canon<V> Eat<V> = HE<V>;
effect Poke<Self_> { fallible op poke(x: Self_) -> Int row { Lg, Alloc }; }
handler HP<T>[l: Lg, al: Alloc] for Poke<T> { fallible poke(x: T) { with c = canon Eat<T>[l, al] { c.eat(x) } } }
canon Poke<Box[heap] Int> = HP<Box[heap] Int>;
fn main[al: Alloc]() -> Int { with l = LgF { with hc = canon Poke<Box[heap] Int>[l, al] { hc.poke(new[al] (1)) } } }
