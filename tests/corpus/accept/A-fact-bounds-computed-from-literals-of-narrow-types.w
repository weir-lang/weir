// corpus.md §5.K.208 A-fact-bounds-computed-from-literals-of-narrow-types ✅ a bound that literals of a narrow type come to leaves as much room as its type has above it
// Found by breaking the self-hosted check: with a mutant of `operation` (value.weir) it told otherwise, and no other case showed it.
//~ OUTCOME value 135
fn u(i: u8) -> u8 { if i < shl_proved(1u8, 7u32) { add_proved(i, 127u8) } else { 0u8 } }
fn v(i: u16) -> u16 { if i < shr_proved(65535u16, 1u32) { add_proved(i, 32768u16) } else { 0u16 } }
fn w(i: i8) -> i8 { if i < sub_proved(100i8, 1i8) { add_proved(i, 29i8) } else { 0i8 } }
fn x(i: Int) -> Int { if i < 4611686018427387903 *% 2 { add_proved(i, 1) } else { 0 } }
fn main() -> Int { from<u8, Int>(u(3u8)) +% x(4) }
