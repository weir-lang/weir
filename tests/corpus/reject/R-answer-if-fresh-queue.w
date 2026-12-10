// corpus.md §5.K.17 R-answer-if-fresh-queue ❌ W-Type

// `once a() cont k { if coin() { resume k(()) } else { cancel k; queue() } }`: the branches have types `R` and a fresh queue (W-Type at the `if`). A fresh queue has no type of its own, so it does not fix the answer type, and the `with` body `1` reports nothing more. (kills `answer_meets`'s `concrete(t)` guard → `true`) One branch returns the `with`'s value `R`, the other a fresh `queue()`: W-Type at the `if`. A fresh queue does not fix the answer type, so the `with` body `1` reports nothing more.
//~ ERROR W-Type @6
effect P { once op a() -> Unit; }
handler Fresh for P { once a() cont k { if coin() { resume k(()) } else { cancel k; queue() } } }
fn main() -> Int { with h = Fresh { h.a(); 1 } }
