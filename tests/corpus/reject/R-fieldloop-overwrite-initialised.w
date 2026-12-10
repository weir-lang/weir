// corpus.md §5.W.17 R-fieldloop-overwrite-initialised ❌ W-ExplicitDrop

// A field loop over an initialised value would overwrite each needs-drop field: assigning over a place of type `f` drops its old value implicitly, which Core W never does (W-ExplicitDrop), so no accepted loop stores into a needs-drop field of initialised storage, and on uninitialised storage `o.[f] = …` is R-Init (clause 3): a field loop builds nothing, a reflected literal does (W-FieldLoop clause 5). Static only.
// --- shared setup ---
effect Decode<Self_> { fallible op decode(n: usize) -> Self_ row {Throw}; }
struct Res: destruct { tag: Str } drop { event(self.tag) }
handler DecRes[t: Throw] for Decode<Res> {
    fallible decode(n: usize) {
        if n == 0usize { t.throw("zero") } else { () };
        if n == 1usize { Res { tag: "one" } } else { Res { tag: "many" } }
    }
}
canon Decode<Res> = DecRes;
struct Triple: destruct { a: Res, b: Res, c: Res }
// --- case ---
//~ ERROR W-ExplicitDrop @19
fn refill<T: reflect struct(Decode)>[t: Throw](o: &mut T, n: usize) -> Unit {
    comptime for f in fields<T>() {
        o.[f] = with h = canon Decode<f>[t] { h.decode(n) };
    }
}
fn main() -> Int { 0 }
