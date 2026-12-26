// corpus.md §5.K.208 A-float-literals-round-once-to-their-type ✅ a literal halfway between two `f32`s rounds up from its own digits, and 16777217 rounds to 16777216, which is not less than itself
// Found by breaking the self-hosted interpreter: with a mutant of `order` (number.weir) it ended otherwise, and no other case showed it.
//~ OUTCOME value 3
fn flag(b: Bool, k: Int) -> Int { if b { k } else { 0 } }
fn main() -> Int {
    let x: f32 = 1.0000000596046448;
    let a = flag(fto_bits(1.0000000596046448f32) == 1065353217u32, 1);
    let b = flag(fto_bits(x) == 1065353217u32, 2);
    let c = flag(fadd(16777217.0f32, 0.0) < 16777216.0f32, 4);
    a +% b +% c
}
