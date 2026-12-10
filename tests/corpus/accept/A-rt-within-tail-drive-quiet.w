// corpus.md §5.E A-rt-within-tail-drive-quiet ✅ a `within names only {}` block in a clause whose runs take frame chunks ends before the clause's tail `resume`
// Neighbour of R-rt-within-tail-drive-frame: the tail `resume` gives `b`'s frame chunk back after the block, so the block runs nothing on `al` (R-FrameAlloc clause 7, decision 6302).
//~ OUTCOME value 1
effect P { once op a() -> Unit; once op b() -> Unit; }
handler H[al: Alloc] for P {
    once a() cont k { let r = resume k(()); r }
    once b() cont k { within names only {} edges {} { () }; resume k(()) }
}
fn main[al: Alloc]() -> Int { with h = H[al] { h.a(); h.b(); 1 } }
