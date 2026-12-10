// corpus.md §5.X.3 R-framealloc-nontail-resume ❌ R-FrameAlloc
//
// `Count` adds to what `resume` returns, so its clause frame lives across the resumed body, which performs `a` again and nests another (R-FrameAlloc clause 6). `Count2` takes `al: Alloc` for them and is accepted. Static only.
//~ ERROR R-FrameAlloc @7
effect E { once op a() -> Int; }
handler Count for E {
    once a() cont k { let r = resume k(1); r +% 1 }
}
handler Count2[al: Alloc] for E {
    once a() cont k { let r = resume k(1); r +% 1 }
}
fn main[al: Alloc]() -> Int { with c = Count { c.a() +% c.a() } +% with d = Count2[al] { d.a() +% d.a() } }
