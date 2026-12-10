// corpus.md §5.K.10 R-cont-with-result ❌ R-ContCapture

// `once park() cont k { let q: Queue[Unit, once] = queue(); push(q, k); q }` returns the continuation past the handler as the `with` result. The clause returns a queue holding its continuation as the `with`'s result, past the handler: a value the handler owns may not become the `with`'s (R-ContCapture).
//~ ERROR R-ContCapture @6
effect Park { once op park() -> Unit; }
handler Out for Park { once park() cont k { let q: Queue[Unit, once] = queue(); push(q, k); q } }
fn main() -> Unit {
    let q = with p = Out { p.park(); queue() };
    drop_empty(q)
}
