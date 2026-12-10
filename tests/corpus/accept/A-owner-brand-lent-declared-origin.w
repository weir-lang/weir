// corpus.md §5.K.55 A-owner-brand-lent-declared-origin ✅ W-Type: `-> &mut {a} Pool` takes the brand of the owner-borrowing parameter its origin names, of two (value 1)
// Result elision (W-Type clause 1, `lent_owner`): of `a` and `b`, only `a` is named, so the body returns `a` at `&mut Pool[a;]` and the call's result names `x`, which `gen_live(x, g)` checks. (kills `src/check/calls.rs:269:75: replace == with != in lent_owner`)
//~ OUTCOME value 1
struct Node: forget copy { key: Int, hits: Int }
fn pick(a: &mut Pool, b: &Pool) -> &mut {a} Pool { a }
fn main[al: Alloc]() -> Int {
    let x = pool[al]();
    let y = pool[al]();
    let m = pick(&mut x, &y);
    let g = gen_new(*m, Node { key: 3, hits: 0 });
    let r = if gen_live(x, g) { 1 } else { 0 };
    destroy x;
    destroy y;
    r
}
