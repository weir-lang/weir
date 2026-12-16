// corpus.md §5.K.42 R-memory-limit-one-over ❌ R-Comptime: evaluating `N` holds one byte more than the memory limit (2^28 bytes)
// (kills `src/interp.rs:1554:21: replace > with == in M<'a, 'p, 't>::within_memory`, `src/interp/place.rs:233:34: replace * with + in M<'a, 'p, 't>::new_obj`, `src/interp/place.rs:233:34: replace * with / in M<'a, 'p, 't>::new_obj`, `src/interp/place.rs:233:39: replace + with * in M<'a, 'p, 't>::new_obj`) Decision 569: A-memory-limit-exact's allocations with `last` one byte longer, 268435457 bytes counted, which the last allocation reaches in one step (never exactly the limit). The `new_obj` mutants count an object and its field as less than 16 bytes each, so `N` evaluates to 7 and the program is accepted. A `const`, since an unchecked corpus run's 10000 fuel units buy at most 80 MiB of zeroing.
//~ ERROR R-Comptime @5
struct Big: forget { b: Array[1048576] u8 }
const N: Int = {
    let a = arena[Alloc]();
    let i = 0;
    loop {
        if i == 255 { break } else { () };
        let r = alloc_ref(a, Big { b: array_repeat(0u8, 1048576) });
        i = i +% 1;
    };
    let last: Array[1036321] u8 = array_repeat(0u8, 1036321);
    7
};
fn main() -> Int { N }
