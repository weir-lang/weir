// corpus.md §5.J A-bound-within-resumed-outer-extern ✅ a clause resumes, inside a `within realtime` block, a continuation whose code calls an extern with no row: that code is charged where it is written, outside the block
// The continuation runs above the block's frame, so the `effect-row` monitor skips the block for code above a continuation resumed from a `with` outside it (core.md §8.22, its `K::ResumeRet` frame watched); the checker charges the `resume` none of `poke`'s `foreign`. Value 1, trace `after, poke, back, end`.
//~ OUTCOME value 1
//~ TRACE after, poke, back, end
extern "C" fn poke(a: Int) -> Int { event("poke"); a }
effect P { once op a() -> Unit; }
handler H[al: Alloc] for P {
    once a() cont k {
        let r = within realtime { let r = resume k(()); event("back"); r };
        event("end");
        r
    }
}
fn main[al: Alloc]() -> Int { with h = H[al] { h.a(); event("after"); let v = poke(1); v } }
