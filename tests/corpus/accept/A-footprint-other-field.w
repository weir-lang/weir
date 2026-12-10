// corpus.md §5.W.5 A-footprint-other-field ✅ R-Footprint: a call writing `s.n` keeps facts about `s.m`
// `grow`'s footprint is `{n}`: the fact `s.m < 10` survives the call.
//~ OUTCOME value 3
struct S: forget copy { n: u32, m: u32 }
fn grow(s: &mut S) -> Unit { s.n = 4294967295u32; }
fn main() -> u32 {
    let s = S { n: 1u32, m: 2u32 };
    if s.m < 10u32 {
        grow(&mut s);
        add_proved(s.m, 1u32)
    } else { 0u32 }
}
