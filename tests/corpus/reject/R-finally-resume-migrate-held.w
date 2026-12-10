// corpus.md §5.K.15 R-finally-resume-migrate-held ❌ R-Bound

// `park` returns an `Rc` as the `with`'s value and parks `k`. `finally` resumes it, and the resumed body suspends on the outer `WorkStealing` while that value is still held. `resume` takes the resumed body's `strict` flag, so the `finally` does too, and the `with` checks it against what it holds; unchecked, migration monitor. (kills `src/check/handlers.rs:223:13: delete field strict from struct Eff expression in Checker<'p>::check_resume`)
//~ ERROR R-Bound @14
// The resumed result is `Rc[_]`, and `_` in the handler is its ambient region, which only the ambient `Free` covers; `fr: Free[heap]` left `destroy r` without `free⟨_⟩` (R-DropRow); since decision 637 `al: Alloc` serves `_` and frees it. With that error gone the `with` is checked against `P`'s resume envelope, which reports the migration first (R-Bound).
//~ UNCHECKED violation migration
effect Park { once op park() -> Unit; }
handler P[al: Alloc](mut q: Queue[Unit, once]) for Park {
    once park() cont k { push(self.q, k); rc[al](2) }
    finally { let k = pop(self.q); let r = resume k(()); destroy r; drop_empty(self.q) }
}
fn main[al: Alloc, fr: Free]() -> Int {
    with io = WorkStealing {
        let v = with p = P[al](queue()) { p.park(); shield { io.readable() }; rc[al](1) };
        let x = *v;
        destroy v;
        x
    }
}
//| let v = with p = P[al, fr](queue()) { p.park(); shield { io.readable() }; rc[al](1) };
