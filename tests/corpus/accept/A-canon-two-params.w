// corpus.md §5.K.168 A-canon-two-params ✅ R-Canon: a `canon` declaration with two type parameters, `canon<A, B> Show<Two<A, B>>`, resolves at `Two<Int, Bool>`: each parameter binds its own part of the argument, `A` the `Int` and `B` the `Bool`
// Decision 3990: `match_pattern` looks up an already-bound parameter by its own name; looked up by another's, `B` would compare against `A`'s `Int`, and `canon Show<Two<Int, Bool>>` would resolve to nothing. Value 7.
//~ OUTCOME value 7
effect Show<Self_> { tail op show(x: &Self_) -> Int; }
struct Two<A, B>: forget { a: A, b: B }
handler ShowTwo<A, B> for Show<Two<A, B>> { tail show(x: &Two<A, B>) { 7 } }
canon<A, B> Show<Two<A, B>> = ShowTwo<A, B>;
fn main() -> Int {
    let t = Two<Int, Bool> { a: 1, b: true };
    with h = canon Show<Two<Int, Bool>> { h.show(&t) }
}
