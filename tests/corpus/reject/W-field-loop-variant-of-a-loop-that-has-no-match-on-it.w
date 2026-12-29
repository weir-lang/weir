// corpus.md §5.K.208 W-field-loop-variant-of-a-loop-that-has-no-match-on-it ❌ W-FieldLoop: a `comptime for` over the variants of `E` binds `s`, and the match inside takes a variant `v` which no loop binds
// Found by breaking the self-hosted check: with a mutant of `Cx::binder` (cx.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR W-FieldLoop @11
//~ UNCHECKED outcome
enum E: forget copy {}
effect Get { tail op get() -> Int;}
handler Hold(mut s: E) for Get {
    tail get() {
        comptime for s in variants<E>() {
            match &self.s {
                [v] => {},
                _ => (),}
        }; 0}
}
fn main() -> Int { 0}
