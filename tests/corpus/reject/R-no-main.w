// corpus.md §5.K.14 R-no-main ❌ W-Name

// A program without `main` is reported at its first item. (kills `src/check/driver.rs:473:49: replace != with == in Checker<'p>::check_main`: the span is the first user item's, not the prelude's)
//~ ERROR W-Name @6
//~ UNCHECKED ill-formed
struct P: forget { x: Int }
fn helper() -> Int { 1 }
//| struct P: forget { x: Int }
//| fn helper() -> Int { 1 }
