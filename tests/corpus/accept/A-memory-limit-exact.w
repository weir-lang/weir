// corpus.md §5.K.42 A-memory-limit-exact ✅ a run holding exactly the memory limit (2^28 bytes) live ends with its value
// (kills `src/interp.rs:1554:21: replace > with >= in M<'a, 'p, 't>::within_memory`) Decision 569: 255 `Big`s in `a` count 1048576 bytes and 16 for the object and for its field each, and `last` 1036320 bytes and 16 for its object: 268435456 in all, which is not past the limit. R-memory-limit-one-over (a `const`) has one byte more. Value 7.
//~ OUTCOME value 7
struct Big: forget { b: Array[1048576] u8 }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let i = 0;
    loop {
        if i == 255 { break } else { () };
        let r = alloc_ref(a, Big { b: array_repeat(0u8, 1048576) });
        i = i +% 1;
    };
    let last: Array[1036320] u8 = array_repeat(0u8, 1036320);
    7
}
