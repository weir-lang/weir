// corpus.md §5.K.197 R-model-frozen-gen-holder-write ❌ W-Type: R-model-frozen-gen-holder with the write made through `w = &b` itself, `*(*[pa] *w).r = 5`, then read through `w` (mutation triage of decision 6723: survivor loans.rs:1019 `handle_holder`)
// W-Type rejects the write, an `&mut` reached through the `Gen` being read-only there (W-Type clause 15), the one report. Until decision 7770 deleted `handle_holder`, R-Loan also reported the read: the pool node's handle dereferenced explicitly, `handle_holder` found it by the `Deref` arm's guard, the holder `b`, and the write ended `w`'s loan. Unchecked, frozen-referent reports the read.
//~ ERROR W-Type @10
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn main[al: Alloc, pa: Panic]() -> Int {
    let n = 0;
    let p = pool[al](); let b = gen_new(p, S2 { r: &mut n });
    let w = &b;
    *(*[pa] *w).r = 5;
    let x = *(*[pa] *w).r;
    destroy p;
    x
}
