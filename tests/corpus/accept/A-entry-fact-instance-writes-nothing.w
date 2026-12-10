// corpus.md §5.W.3 A-entry-fact-instance-writes-nothing ✅ R-EntryFact
// Neighbour of A-entry-fact-instance-writes-after: the instance `t` hands writes nothing, so no fact dies at the call (R-EntryFact, decision 675).
//~ OUTCOME value 3
struct V: forget copy { len: u32, cap: u32 }
struct P: forget { x: Int }
effect Tick { tail op tick() -> Unit; }
handler H<r: region>(mut p: Ref[r] P) for Tick {
    tail tick() { () }
}
fn at[t: Tick](v: &V, i: u32) -> u32 requires i < v.len {
    let k = add_proved(i, 1u32);
    t.tick();
    k
}
fn g<r: region>(v: &V, i: u32, p: Ref[r] P) -> u32 {
    with t = H(p) {
        if i < v.len { at[t](v, i) } else { 0u32 }
    }
}
fn main[al: Alloc]() -> u32 {
    let a = arena[al]();
    let p = alloc_ref(a, P { x: 7 });
    let v = V { len: 3u32, cap: 10u32 };
    g(&v, 2u32, p)
}
