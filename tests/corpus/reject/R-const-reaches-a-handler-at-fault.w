// corpus.md §5.K.208 R-const-reaches-a-handler-at-fault ❌ R-Linear: `Solo` never empties its slots; the `const` whose evaluation would install it has no value for that, and is told nothing of its endless loop
// Found by breaking the self-hosted check: with a mutant of `ahead` (reach.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Linear @6
//~ UNCHECKED outcome
effect Tasks { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Solo(s: Slots[Unit, once]) for Tasks shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
}
const N: Int = loop { with t = Solo(slots[Alloc]()) {}; };
fn main() -> Int { 0 }
