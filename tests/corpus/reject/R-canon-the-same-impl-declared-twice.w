// corpus.md §5.K.208 R-canon-the-same-impl-declared-twice ❌ R-Canon: `Consume<G>` has two canonical handlers, though both name the same one
// Found by breaking the self-hosted check: with a mutant of `overlapped` (canon.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Canon @9
//~ UNCHECKED outcome
effect Consume<Self_> { tail op consume(x: Self_) -> Unit row {}; }
handler DropIt<T> for Consume<T> { tail consume(v: T) { destroy v } }
struct G: destruct {}
canon Consume<G> = DropIt<G>;
canon Consume<G> = DropIt<G>;
fn main() -> Int { 0 }
