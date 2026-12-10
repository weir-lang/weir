// corpus.md §5.K.17 A-answer-fixed-queue-fresh-body ✅ R-answer-fixed-fresh-queue's neighbour: `let r: Queue[Int, once] = resume k(())` fixes the answer type to the queue type, which admits the body's fresh `queue()` (decision 285)
//~ OUTCOME value 1
//~ TRACE a

effect P { once op a() -> Unit; }
handler Keep[al: Alloc] for P { once a() cont k { event("a"); let r: Queue[Int, once] = resume k(()); r } }
fn main[al: Alloc]() -> Int {
    let q: Queue[Int, once] = with h = Keep[al] {
        h.a();
        queue()
    };
    drop_empty(q);
    1
}
