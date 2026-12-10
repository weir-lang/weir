// corpus.md §5.J R-bound-root-test-alloc ❌ R-BoundSupply: a `#[test]` within `realtime` allocates on the root `Alloc`
// A test is a root function (W-Root): `weir test` runs it as the entry of its own run, the root supplying its capabilities, so the root `Alloc`'s row is held to its limit at its capability (@7). `main` calling it is an ordinary limited call (@8), which lets the unchecked run reach the test body: `effect-row` fires at the allocation (BoundHunt t01).
//~ ERROR R-BoundSupply @7
//~ ERROR R-BoundSupply @8
//~ UNCHECKED violation effect-row
#[test]
fn rt_alloc[al: Alloc]() -> Unit within realtime { let v = new[al] (3); let r = *v; event("x"); destroy v }
fn main[al: Alloc]() -> Unit { rt_alloc[al]() }
//| #[test]
//| fn rt_alloc() within realtime with Alloc { let v = Box::new(3); let r = *v; event("x") }
