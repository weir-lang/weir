// corpus.md §5.W.17 R-reflect-raw-field ❌ R-Reflect

// The prelude's `Buf<T>` holds `data: Ptr[home] T`, whose obligations only `unsafe` code may maintain (R-UnsafeScope clause 6); a write through `x.[f]` in safe code could break them, so `reflect` admits no type with a raw-pointer field (R-Reflect clause 2). Static only.
// --- shared setup ---
use std::buf::{Buf};
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler DeriveEq<T: reflect(Eq)> for Eq<T> {
    tail eq(__self: &T, o: &T) {
        comptime for v in variants<T>() {
            match &*__self { [v] => return true, _ => () }
        };
        false
    }
}
// --- case ---
//~ ERROR R-Reflect @17
canon<T: canon(Eq)> Eq<Buf<T>[_]> = DeriveEq<Buf<T>[_]>;
fn main() -> Int { 0 }
//| impl<T: Eq> Eq for Buf<T> = DeriveEq;
