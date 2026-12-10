// corpus.md §5.W.25 A-array-repeat ✅ R-Array: `array_repeat(x, n)` makes `n` copies of a `copy` value, `n` a literal or a `usize` `const`; an element is changed in place through `array_mut` and read back through `array_get` (decision 4350)
// Eight idle voices, voice 3's gain raised by 7 twice through a callee taking `&mut Array[8] Voice`; `LEN` is a `usize` `const`. Value: voice 3's gain 14 plus element 3 of the four zero bytes `zs` (0) plus voice 0's position 0, plus 28 → 42.
//~ OUTCOME value 42
const LEN: usize = 8usize;
struct Voice: forget copy { pos: usize, gain: i32 }
fn bump(a: &mut Array[8] Voice, i: usize) -> Unit {
    if i < 8usize {
        let v = array_mut(a, i);
        (*v).gain = (*v).gain +% 7i32;
    } else { () }
}
fn main() -> Int {
    let voices: Array[LEN] Voice = array_repeat(Voice { pos: 0usize, gain: 0i32 }, LEN);
    bump(&mut voices, 3usize);
    bump(&mut voices, 3usize);
    let zs = array_repeat(0u8, 4usize);
    let z = from<u8, Int>(array_get(&zs, 3usize));
    from<i32, Int>(array_get(&voices, 3usize).gain) +% z +% wrap<usize, Int>(array_get(&voices, 0usize).pos) +% 28
}
