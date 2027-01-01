// corpus.md §5.W.17 R-override-knows-what-no-op-meets ❌ R-Override: a function that runs for one bounded by a trait knows an argument of the trait's that none of its ops takes, and lends out of it

// No op of `Conv` takes a `B`, so a caller of `Conv__pick` takes `B` for closed (R-ShapeStable clause 12): `r` is `d`, or an element of `xs` whole, and no `Int` within one. At `Tn` it is such an `Int` (clause 7), which a push that moves the elements leaves dangling, the caller's `r` still good.
// --- shared setup ---
use std::buf::{Buf, Buf::index_ref as buf_ref};
effect Conv<Self_, B> { tail op is(__self: &Self_) -> Bool row {}; }
struct Kz: forget { z: Int }
struct Tn: forget { k: Int }
handler Conv__Kz for Conv<Kz, Tn> shared { tail is(__self: &Kz) { true } }
// --- case ---
//~ ERROR R-Override @13
fn Conv__pick<Self_: canon(Conv<B>), B: owned>(s: &Self_, xs: &Buf<B>, i: usize, d: &Int) -> &{xs[i], d} Int requires i < xs.len { d }
fn Conv__Kz__pick(s: &Kz, xs: &Buf<Tn>, i: usize, d: &Int) -> &{xs[i], d} Int requires i < xs.len { let t = buf_ref<Tn>(xs, i); &t.k }
canon Conv<Kz, Tn> = Conv__Kz { Conv__pick = Conv__Kz__pick };
fn main() -> Int { 0 }
