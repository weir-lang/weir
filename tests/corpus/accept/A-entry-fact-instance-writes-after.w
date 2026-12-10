// corpus.md §5.W.3 A-entry-fact-instance-writes-after ✅ R-EntryFact
// `at[t](v, i)` under `if i < v.len`: the instance `t` hands runs the clause of `H`, which writes region storage through its state, but only once `at` is entered, after its entry fact `i < v.len` is checked, so the caller's `if` entails it (R-EntryFact, R-OverflowFact clause 8, decision 675). Decision 665 made the handed instance forget the facts before the entry check.
//~ OUTCOME value 3
struct V: forget copy { len: u32, cap: u32 }
struct P: forget { x: Int }
effect Tick { tail op tick() -> Unit; }
handler H<r: region>(mut p: Ref[r] P) for Tick {
    tail tick() { self.p.x = 5 }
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
