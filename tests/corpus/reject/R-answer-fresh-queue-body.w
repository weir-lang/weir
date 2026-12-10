// corpus.md §5.K.17 R-answer-fresh-queue-body ❌ R-Bound

// `let q: Queue[Int, once] = with h = Twice[f] { h.a(); queue() }`, where `Twice` reads the `with`'s value twice: a fresh `queue()` is some `Queue`, linear, which `Twice`'s answer bound (copy) must admit: R-Bound at the body. Before decision 334 the answer bound was not checked against a fresh `queue()`, and the clauses, rechecked at the `with` under the queue type, failed there (W-Type, W-Move with a note at the `with`). Unchecked, object-liveness monitor. (kills `answer_check`'s `unfixed || …` → `&&`)
//~ ERROR R-Bound @8
//~ UNCHECKED violation object-liveness
effect P { once op a() -> Unit; }
handler Twice[f: Fatal, al: Alloc] for P { once a() cont k { let r = resume k(()); let s = r; let t = r; f.fatal("done") } }
fn main[f: Fatal, al: Alloc]() -> Unit { let q: Queue[Int, once] = with h = Twice[f, al] { h.a(); queue() }; drop_empty(q) }
