// corpus.md §5.K.14 A-tail-op-callback-not-child ✅ Only a `Spawn` op defers its callback as a child; a `tail` op of another effect runs it before returning, so `p` may move afterwards

// (kills `src/check/calls.rs:999:41: replace && with || in Checker<'p>::check_perform`)
//~ OUTCOME value 1
struct P: forget { x: Int }
effect Run { tail op run(f: fn() -> Unit) -> Unit; }
handler Now for Run { tail run(f: fn() -> Unit) { f() } }
fn main() -> Int {
    with r = Now {
        let p = P { x: 1 };
        r.run(|| -> Unit { let y = p.x; () });
        let q = p;
        q.x
    }
}
//| struct P: forget { x: Int }
//| effect Run { tail op run(f: fn() -> Unit) -> Unit; }
//| handler Now for Run { tail run(f: fn() -> Unit) { f() } }
//| fn main() -> Int {
//|     with r = Now {
//|         let p = P { x: 1 };
//|         r.run(|| -> Unit { let y = p.x; () });
//|         let q = p;
//|         q.x
//|     }
//| }
