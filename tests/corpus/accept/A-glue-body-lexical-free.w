// corpus.md §5.K.42 A-glue-body-lexical-free ✅ R-DropRow: a `destroy` written in a `drop` block, or in a closure made there, resolves its glue's `Free[r]` and a box's `free⟨r⟩` in the block's scope (its own capabilities), while the fields the block leaves are destroyed with what the destroy site resolves (decisions 552, 582)
// `destroy[t] o` passes `t`, not the innermost `t2` serving `a` (and `destroy[h] hp` passes `h`, not the innermost `h2` serving `heap`). The `drop` block's own `f`/`g` is `t`/`h`, so `In`'s glue and `b`'s reclaim written there, directly or in a closure `k`, take `t`/`h` (`arena`, `heap`); the field the block leaves takes the site's `caps` first, `t`/`h` (`arena`, `heap`; it took the innermost `t2`/`h2` while `caps` went positionally to the outermost `drop`, decision 2160). A native glue lowered the written destroys with the site's capabilities, and a closure parameter typed `In[home]` left `home` unresolved. Since decision 637 a glue cannot perform `free` without a block an `alloc` returned, so the `f.free(0)` probes are gone and the trace no longer names the arena or pool instance chosen (boxes in an owner's region are reclaimed at release, performing nothing).
//~ OUTCOME value 1
//~ TRACE Out, In, In, Out2, In, In, Hp, heap, heap
struct P: forget copy { x: Int }
struct In: destruct { b: Box[home] P } drop[f: Free[home]] { event("In") }
struct Out: destruct { w: In[home], v: In[home] } drop[f: Free[home]] {
    event("Out");
    let w = self.w;
    let k = |x: In[home]| -> Unit { destroy x };
    k(w)
}
struct Out2: destruct { w: In[home], v: In[home] } drop[f: Free[home]] {
    event("Out2");
    let w = self.w;
    destroy w
}
struct Hp: destruct { b: Box[heap] P, c: Box[heap] P } drop[g: Free[heap]] {
    event("Hp");
    let b = self.b;
    destroy b
}
handler Tag[up: Free] for Free region up { tail free(p: Mem[_]) { event("arena"); up.free(p) } }
handler Tag2[up: Free] for Free region up { tail free(p: Mem[_]) { event("arena2"); up.free(p) } }
handler HeapTag[up: Free] for Free region up { tail free(p: Mem[_]) { event("heap"); up.free(p) } }
handler HeapTag2[up: Free] for Free region up { tail free(p: Mem[_]) { event("heap2"); up.free(p) } }
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    with a {
        with t = Tag[a.free] {
            with t2 = Tag2[a.free] {
                let o: Out[a] = Out { w: In { b: new[a.alloc] P { x: 1 } }, v: In { b: new[a.alloc] P { x: 2 } } };
                destroy[t] o;
                let o: Out2[a] = Out2 { w: In { b: new[a.alloc] P { x: 1 } }, v: In { b: new[a.alloc] P { x: 2 } } };
                destroy[t] o;
                1
            }
        }
    };
    with h = HeapTag[fr] {
        with h2 = HeapTag2[fr] {
            let hp = Hp { b: new[al] P { x: 1 }, c: new[al] P { x: 2 } };
            destroy[h] hp;
        }
    };
    1
}
