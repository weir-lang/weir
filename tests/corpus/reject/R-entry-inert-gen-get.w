// corpus.md §5.K.28 R-entry-inert-gen-get ❌ R-EntryFact
// `gen_get` runs a panic site and is not inert, so the local `i` passed before it stands for no term (a literal would, decision 12440); the leaves-fields mutant (facts.rs 1174) would admit it.
//~ ERROR R-EntryFact @9
fn f(i: u32, n: u32) -> u32 requires i < 10u32 { add_proved(i, 1u32) +% n }
fn main[al: Alloc, pn: Panic]() -> u32 {
    let p = pool[al]();
    let g = gen_new(p, 4u32);
    let i = 3u32;
    let r = f(i, gen_get[pn](g));
    destroy p;
    r
}
