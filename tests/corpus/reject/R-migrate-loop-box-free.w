// corpus.md §5.O.8 R-migrate-loop-box-free ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// `loop { let b = new[a] P { x: 1 }; destroy b; if coin() { t.throw("done") } else { shield { mv.readable() } } }`: the next iteration's `destroy` follows the migration. The loop's fixpoint carries what a migration left behind to the body's start (migration monitor). The migration at the end of one iteration precedes the next iteration's `destroy b`, which frees through the exclusive `fr`.
//~ ERROR R-Migrate @13
//~ UNCHECKED violation migration
struct P: forget { x: Int }
handler MyFree[b: Free](tag: Int) for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
fn main[a: Alloc, f: Free, t: Throw]() -> Int { with mv = WorkStealing {
    with fr = MyFree[f](0) {
        loop {
            let b = new[a] P { x: 1 };
            destroy b;
            if coin() { t.throw("done") } else { shield { mv.readable() } }
        }
    }
} }
