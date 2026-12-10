// corpus.md §5.K.50 R-generic-drops-free-other-region ❌ R-DropRow: a `drops` bound's `Free` reclaims only its own region, so destroying a value that also holds a box in region `r` needs `free⟨r⟩`
// (kills `src/check/drops.rs:448:72: replace == with != in Checker<'p>::check_destroy_value`, `src/check/drops.rs:448:45: replace && with || in Checker<'p>::check_destroy_value`) `ok` takes `f: Free[r]`, which serves both. Static only.
//~ ERROR R-DropRow @5
struct H<T, U>: destruct { x: T, b: U }
fn kill<T: drops {f}, r: region>[f: Free](v: H<T, Box[r] Int>) -> Unit { destroy[f] v }
fn ok<T: drops {f}, r: region>[f: Free[r]](v: H<T, Box[r] Int>) -> Unit { destroy[f] v }
fn main() -> Unit { () }
