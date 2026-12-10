// corpus.md §5.G R-root-test-pub ❌ PARSE (W-Root): `#[test]` is followed by a `fn` that is not `pub`; a test is checked under the root's signatures, never under declared bounds (decision 1050)
//~ PARSE @4
#[test]
pub fn t() -> Unit { () }
fn main() -> Unit { () }
