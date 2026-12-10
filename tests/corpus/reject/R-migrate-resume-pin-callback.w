// corpus.md §5.C R-migrate-resume-pin-callback ❌ R-Migrate: a `with` body calls a callback after a perform whose clause holds non-portable state across `resume`, and the caller's closure for it suspends on `WorkStealing`
// Decision 3042 (hole, found by review during the R-Envelope simplification attempt, decision 3040). `Hold`'s clause keeps an `Rc` across a non-tail `resume` (`Park`'s `finally` across the parked body's resume, `Tok`'s clause an exclusive `Counter` token), so its resume envelope admits no migration, but the body's calls of `g` were only narrowed by that envelope, never pinned. `main`'s closure suspends on `WorkStealing` and moves the task, with the clause's frame, to another thread. Shapes: `g` called directly, through a callee, through a let-bound closure, under `Tok` and under `Park`'s `finally`; the base checker accepted each. Now those callback calls are pinned and each call in `main` is R-Migrate. Migration monitor.
//~ ERROR R-Migrate @26
//~ ERROR R-Migrate @27
//~ ERROR R-Migrate @28
//~ ERROR R-Migrate @29
//~ ERROR R-Migrate @30
//~ UNCHECKED violation migration
effect P { once op p() -> Unit; }
handler Hold[al: Alloc, fr: Free] for P shared { once p() cont k { let r = rc[al](1); resume k(()) on_abort { destroy r }; let x = *r; destroy r; () } }
handler Park[al: Alloc, fr: Free](mut q: Queue[Unit, once]) for P shared {
    once p() cont k { push(self.q, k) }
    finally { let r = rc[al](1); let k = pop(self.q); resume k(()) on_abort { destroy r }; let x = *r; destroy r; drop_empty(self.q) }
}
effect Tick { tail op tick() -> Unit; }
handler Counter(mut n: Int) for Tick { tail tick() { self.n = self.n +% 1 } }
handler Tok[al: Alloc] for P shared { once p() cont k { with t = Counter(0) { resume k(()); t.tick() } } }
fn inner(f: fn() -> Unit) -> Unit { f() }
fn direct[al: Alloc, fr: Free](g: fn() -> Unit) -> Unit { with c = Hold[al, fr] { c.p(); g() } }
fn callee[al: Alloc, fr: Free](g: fn() -> Unit) -> Unit { with c = Hold[al, fr] { c.p(); inner(g) } }
fn closure[al: Alloc, fr: Free](g: fn() -> Unit) -> Unit { let c2 = || -> Unit { g() }; with c = Hold[al, fr] { c.p(); c2() } }
fn token[al: Alloc](g: fn() -> Unit) -> Unit { with c = Tok[al] { c.p(); g() } }
fn finally[al: Alloc, fr: Free](g: fn() -> Unit) -> Unit { with c = Park[al, fr](queue()) { c.p(); g() } }
fn main[al: Alloc, fr: Free]() -> Int {
    with io = WorkStealing {
        direct[al, fr](|| -> Unit { io.readable() });
        callee[al, fr](|| -> Unit { io.readable() });
        closure[al, fr](|| -> Unit { io.readable() });
        token[al](|| -> Unit { io.readable() });
        finally[al, fr](|| -> Unit { shield { io.readable() } })
    };
    0
}
