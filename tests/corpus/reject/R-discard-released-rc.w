// corpus.md §5.K.33 R-discard-released-rc ❌ R-Escape, R-Linear: `discard l` after `destroy t` uses `l`, which holds a handle into `t`, and abandons the handle; `k` is never consumed. Unchecked, the release ran the cell's glue, so the handle abandons nothing and the linear monitor reports `k`
// (kills `src/interp/drop.rs:293:29: replace match guard !self.objs[o].destroyed() with true in M<'a, 'p, 't>::abandoned`) A handle whose cell's glue already ran owns nothing `discard` could abandon; the mutant reports it (explicit-drop) before `k`'s scope ends.
//~ ERROR R-Linear @13
//~ ERROR R-Escape @15
//~ ERROR R-Linear @15
//~ UNCHECKED violation linear
struct B: destruct { x: Int } drop { event("b") }
struct L: linear { r: Rc[home] B }
struct K: linear {}
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let l = L { r: with t { rc[t.alloc](B { x: 1 }) } };
    let k = K {};
    destroy t;
    discard l
}
