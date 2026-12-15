// corpus.md §5.V R-generic-with-home-and-cleanup ❌ R-HandOut, W-Type, R-Home, R-Migrate, R-Loan, W-TypeArity, R-TypeBound, R-UnusedCap, R-Spawn
// Generic handler installation (`check_with`): bad type arity returns early (W-TypeArity), a handler field whose type does not mention `_` does not fix the instance's ambient region (R-Home when a second field conflicts with the capability's region, W-Type before decision 3020), `cleanup` substitutes the handler's type arguments into `self` fields read by `finally` so holding `H<Rc[_] P>` across a migration point is R-Migrate (migration monitor), and `clause_precheck` runs `finally` when a suspending op returns `T` (which may carry a borrow) so a loan from `finally`'s `resume` is caught by R-Loan (receiver-loan monitor). Since decision 254 `TwoRef<Ref[a1] P>` is also R-TypeBound: `T: copy` admits no region handle.
//~ ERROR R-UnusedCap @23
//~ ERROR R-HandOut @35
//~ ERROR W-TypeArity @45
//~ ERROR R-Home @52
//~ ERROR R-Home @53
//~ ERROR R-Spawn @53
//~ ERROR R-TypeBound @53
//~ ERROR W-Type @54
//~ ERROR R-TypeBound @58
//~ ERROR R-Migrate @59
//~ ERROR R-Loan @66
// bad_mig: `H<Rc[_] P>` also fails H's bounds at the installation (R-TypeBound @55): `Rc` is destruct, not `forget`, and destroying it frees storage in `_`, which H's `T: forget` bound does not supply. The migration error (R-Migrate @56) still fires.
//~ UNCHECKED violation migration
struct P: forget { x: Int }
effect E { tail op nop() -> Unit; }
effect Get<T> { once op get() -> T; tail op touch() -> Unit; }
handler H<T: forget>(v: T) for E {
    tail nop() { () }
    finally { let v = self.v; forget v }
}
handler RegH<T: copy>[f: Free](x: T, r: Ref[_] P) for E {
    tail nop() { () }
}
handler RegNamed(p: Ref[heap] P, r: Ref[_] P) for E {
    tail nop() { () }
}
handler TwoRef<T: copy>(x: T, r1: Ref[_] P, r2: Ref[_] P) for E {
    tail nop() { () }
}
handler FinGet(mut n: Int, mut q: Queue[&Int, once]) for Get<&Int> {
    once get() cont k { push(self.q, k); 0 }
    tail touch() { self.n = self.n +% 1 }
    finally { let k = pop(self.q); resume k(&self.n); drop_empty(self.q) }
}
fn ok_mig() -> Unit {
    with io = WorkStealing {
        with e = H<Int>(1) {
            io.readable()
        }
    }
}
fn bad_arity() -> Unit {
    with e = H<Int, Int>(1) { e.nop() }
}
fn bad_home[alloc: Alloc]() -> Unit {
    let a1 = arena[alloc]();
    let a2 = arena[alloc]();
    let r1 = alloc_ref(a1, P { x: 1 });
    let r2 = alloc_ref(a2, P { x: 2 });
    with e = RegH<Int>[a1.free](0, r2) { e.nop() };
    with e = TwoRef<Ref[a1] P>(r1, r1, r2) { e.nop() };
    with e = RegNamed(r2, r1) { e.nop() }
}
fn bad_mig[alloc: Alloc]() -> Unit {
    with io = WorkStealing {
        with e = H<Rc[_] P>(rc[alloc](P { x: 1 })) {
            io.readable()
        }
    }
}
fn bad_loan() -> Int {
    with g = FinGet(1, queue()) {
        let r = g.get();
        g.touch();
        *r
    }
}
fn main[alloc: Alloc]() -> Unit { bad_mig[alloc]() }
