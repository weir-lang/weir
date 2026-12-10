// corpus.md §5.W.17 R-canon-nested-included-alloc ❌ R-DropRow: a generic canonical clause installs a nested canonical handler whose row's `Base` it supplies with a `Top` (`effect Top : Base`) beside its `Alloc`, the nested clause handing `V` to a callee holding `Base` alone, and the `canon` declaration fixes `T` at a `Box` (decision 7366)
// What the nested installation supplies is mapped capability by capability (`canon_use_pools`): the `Base` its destroyer holds is not a `Free`, so the clause's `Alloc` is not taken for it, and the outer trait row met with that pool holds no `Free` for the box (R-Canon clause 11). Unchecked, `ambient` fires where `gb`'s `destroy` reclaims the box with no `Free`. The accepted neighbour is A-canon-nested-alloc-free, whose nested destroyer holds the `Free` the clause's `Alloc` supplies (an `Int` here is outside the native slice: `canon Eat<Int>` without `Base`).
//~ ERROR R-DropRow @14
//~ UNCHECKED violation ambient
effect Base { tail op base(n: Int) -> Unit; }
effect Top : Base { }
handler TopF for Top shared { tail base(n: Int) { () } }
fn gb<U: drops {b}>[b: Base](x: U) -> Int { destroy x; 0 }
effect Eat<Self_> { fallible op eat(x: Self_) -> Int row { Base, Alloc }; }
handler HE<V>[b: Base, al: Alloc] for Eat<V> { fallible eat(x: V) { gb<V>[b](x) } }
canon<V> Eat<V> = HE<V>;
effect Poke<Self_> { fallible op poke(x: Self_) -> Int row { Top, Alloc }; }
handler HP<T>[t: Top, al: Alloc] for Poke<T> { fallible poke(x: T) { with c = canon Eat<T>[t, al] { c.eat(x) } } }
canon Poke<Box[heap] Int> = HP<Box[heap] Int>;
fn main[al: Alloc]() -> Int { with t = TopF { with hc = canon Poke<Box[heap] Int>[t, al] { hc.poke(new[al] (1)) } } }
