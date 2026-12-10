// corpus.md §5.D.1 R-identity-canon-installed-args ❌ R-Canon, W-Type: `canon Eat<Box[heap] P> = HE<Int>`, a handler of `Eat<Int>`, installed at `canon Eat<Box[heap] P>` and handed an arena box
// Decision 12877 (a mutant of the review's diff survived without it). Unchecked, `region-identity` fires at `eat`'s argument: the effect arguments the handler handles name no region, so the op's parameter is walked at those the installation wrote (core.md §8.25 position 6).
//~ ERROR R-Canon @9
//~ ERROR W-Type @12
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
effect Eat<Self_> { tail op eat(x: Self_) -> Int; }
handler HE<V: forget> for Eat<V> { tail eat(x: V) { forget x; 1 } }
canon Eat<Box[heap] P> = HE<Int>;
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let n = with a { with c = canon Eat<Box[heap] P>[] { c.eat(new[a.alloc] P { x: 1 }) } };
    destroy a;
    n
}
