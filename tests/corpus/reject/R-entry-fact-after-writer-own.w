// corpus.md §5.W.3 R-entry-fact-after-writer-own ❌ R-EntryFact: an argument evaluated after an argument that writes its own place stands for no term the facts before the writer gave: `set(&mut j)` sets `j` to 9 before `j` is read (decision 12440)
// Unchecked, `below` is entered with `i = 9` and the `fact` monitor fires. A local read before the writer stands for no term either (`first(j, set(&mut j))`), although its value is the one the callee receives: only a constant does, and `add_proved(j, 0u32)` over a local is none, though the facts read it as `j`, which the block after it sets to 1 where 9 was passed.
//~ ERROR R-EntryFact @12
//~ ERROR R-EntryFact @14
//~ ERROR R-EntryFact @16
//~ UNCHECKED violation fact
fn set(p: &mut u32) -> u32 { *p = 9u32; 1u32 }
fn below(pad: u32, i: u32) -> u32 requires i < 3 { i }
fn first(i: u32, pad: u32) -> u32 requires i < 3 { i }
fn main() -> u32 {
    let j = 2u32;
    let a = below(set(&mut j), j);
    j = 2u32;
    let b = first(j, set(&mut j));
    j = 9u32;
    let c = first(add_proved(j, 0u32), { j = 1u32; 0u32 });
    a +% b +% c
}
