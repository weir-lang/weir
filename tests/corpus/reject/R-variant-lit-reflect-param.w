// corpus.md §5.W.17 R-variant-lit-reflect-param ❌ W-FieldLoop: `[v] {}` over a `reflect` parameter

// A `reflect` bound promises nothing of the payload fields of `T`'s variants, so `[v] {}` is refused in the generic body even where every instance is fieldless (W-FieldLoop clause 5): acceptance reads the declaration `v` ranges over, here none. Static only.
// --- shared setup ---
enum Colour: forget copy { R, G }
fn first<T: reflect>() -> Option<T> {
    comptime for v in variants<T>() { return Some<T>([v] {}) };
    None<T>()
}
// --- case ---
//~ ERROR W-FieldLoop @7
fn main() -> Int { match first<Colour>() { Some(c) => 1, None => 0 } }
