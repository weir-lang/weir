// corpus.md §5.K.58 R-rt-param-owner-alloc-ref ❌ R-BoundSupply: `realtime` code places values with `alloc_ref` and `leak_ref` in an arena it is lent, and lends it on to a helper that does, whose backing is not in view
// R-Owner clause 7: an allocation through an owner whose backing is not in view charges `Alloc`, made once for every use of an owner's backings (`owner_charge`), so `alloc_ref`, `leak_ref` and the call of `place`, which enters the backing of the arena it is lent, each charge it; only `gen_new` and `new[s.alloc]` did (decision 5420, R-rt-param-owner-alloc). Each function's summary so says it enters the backing of the arena it is lent, and `realtime`'s names admitting `Alloc`, `main`'s calls hand each one the arena's backing, the root `Alloc`, whose clause row `{heap, block, halt}` `realtime` excludes (R-BoundSupply clause 2). Unchecked, `effect-row` fires where the arena's backing allocates through the root `Alloc` inside `rt`.
//~ ERROR R-BoundSupply @14
//~ ERROR R-BoundSupply @15
//~ ERROR R-BoundSupply @16
//~ UNCHECKED violation effect-row
struct Q: forget { x: Int }
fn place(a: &mut Arena) -> Int { let q = alloc_ref(*a, Q { x: 3 }); q.x }
fn rt_a(a: &mut Arena) -> Int within realtime { let q = alloc_ref(*a, Q { x: 1 }); q.x }
fn rt_l(a: &mut Arena) -> Int within realtime { let l = leak_ref(*a, Q { x: 2 }); l.x }
fn rt_h(a: &mut Arena) -> Int within realtime { place(a) }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let n = rt_a(&mut a)
        +% rt_l(&mut a)
        +% rt_h(&mut a);
    destroy a;
    n
}
