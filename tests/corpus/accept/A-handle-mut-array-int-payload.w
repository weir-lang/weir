// corpus.md §5.S.2 A-handle-mut-array-int-payload ✅ value 8: R-handle-mut-array-get-copy-out's neighbour, an `Int` array in an `Rc`'s payload read by `array_get` and written by `array_replace`
// `array_get` copies an `Int` and `array_replace` writes the payload in place, a built-in that writes an operand (decision 82; decision 7713). Value 2 + 1 + 5.
//~ OUTCOME value 8
struct S3: forget { a: Array[2] Int }
fn main[al: Alloc]() -> Int { let b = rc[al](S3 { a: [1, 2] }); let x = array_get(&(*b).a, 1usize); let o = array_replace(&mut (*b).a, 0usize, 5); let v = x +% o +% array_get(&(*b).a, 0usize); destroy b; v }
