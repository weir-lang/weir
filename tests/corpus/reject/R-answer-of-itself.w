// corpus.md §5.K.17 R-answer-of-itself ❌ W-Type: a clause hands back `[r]`, an array of the answer `r` it was given, so the answer type would be an array of itself (decision 16732)
//~ ERROR W-Type @5
effect P { once op a() -> Unit; }
handler Wrap[al: Alloc] for P {
    once a() cont k { let r = resume k(()); [r] }
}
fn main[al: Alloc]() -> Int { let t = with h = Wrap[al] { h.a(); [5] }; 1 }
