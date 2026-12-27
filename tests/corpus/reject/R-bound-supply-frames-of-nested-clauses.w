// corpus.md §5.X R-bound-supply-frames-of-nested-clauses ❌ R-BoundSupply: a clause that goes on after its `resume` takes its frame from the handler's first `Alloc`, which a limit that holds a perform on it excludes
// Nothing in the clause names that `Alloc` (R-FrameAlloc clause 6), and the self-hosted checker looked for the name (decision 16615; the matrix rows frame-kernel-{nested,cancel}-view-*-ws-within). Static only.
//~ ERROR R-BoundSupply @7
effect Yield { once op yield_(v: Int) -> Unit; }
handler Twice[al: Alloc] for Yield shared { once yield_(v: Int) cont k { resume k(()); () } }
fn main[al: Alloc]() -> Int {
    with s = Twice[al] { within names only {Yield} { s.yield_(1); s.yield_(2) } };
    0
}
