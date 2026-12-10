// corpus.md §5.D.1 A-pool-destroy-remaining-lifo ✅ R-GenCheck, R-DropRow
// A `Pool` owner tracks stored `destruct` values in its release list `Pool[File]`: `gen_free` moves a node out so the caller destroys it explicitly, while `destroy[fs] p` runs the destructors of the nodes still live in `p` in reverse allocation order.
//~ OUTCOME value ()
//~ TRACE freed_early, close_3, close_1
effect Fs { tail op close(tag: Str) -> Unit; }
handler FsLog for Fs { tail close(tag: Str) { event(tag) } }
struct File: destruct { tag: Str } drop[fs: Fs] { fs.close(self.tag) }
struct B: destruct { x: Int } drop { event("b") }
fn release_pool[fs: Fs](p: Pool[File]) -> Unit {
    destroy[fs] p
}
fn peek_gen(g: Gen[_] Pool[File, B]) -> Unit { () }
fn join_gen[al: Alloc, fs: Fs](c: Bool) -> Unit {
    let p = pool[al]();
    let u = pool[al]();
    let v = pool[al]();
    let _x = gen_new(u, File { tag: "u" });
    let _z = gen_new(v, B { x: 2 });
    let gu: Gen[p] Pool[File, B] = gen_new(p, u);
    let gv: Gen[p] Pool[File, B] = gen_new(p, v);
    let r = if c { gu } else { gv };
    peek_gen(r);
    destroy[fs] p
}
fn main[al: Alloc, pn: Panic]() -> Unit {
    with fs = FsLog {
        if false { join_gen[al, fs](coin()) } else { () };
        let _oa = Some<Arena>(arena[al]());
        let p = pool[al]();
        let g1 = gen_new(p, File { tag: "close_1" });
        let g2 = gen_new(p, File { tag: "freed_early" });
        let g3 = gen_new(p, File { tag: "close_3" });
        let early = gen_free[pn](p, g2);
        destroy[fs] early;
        let _ = g1;
        let _ = g3;
        release_pool[fs](p)
    }
}
