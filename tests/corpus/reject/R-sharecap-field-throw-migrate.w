// corpus.md §5.L.6 R-sharecap-field-throw-migrate ❌ R-Migrate: A-sharecap-stateless-throw-migrate with a field in `Fail`: an exclusive receiver with state keeps its token on one thread (decision 6125) Its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// `Fail(code)` has state its clauses read, so its exclusive token is affine (R-ShareCap clause 1): `t`, live across `WorkStealing`'s S edge and performed after it, may be used on another thread (migration monitor).
//~ ERROR R-Migrate @8
//~ UNCHECKED violation migration
handler Fail(code: Int) for Throw<Int> { raise throw(e: Int) { e +% self.code } }
fn main() -> Int { with mv = WorkStealing {
    with t = Fail(1) {
        shield { mv.readable() };
        t.throw(6)
    }
} }
//| handler Fail(code: Int) for Throw<Int> { raise fn throw(e: Int) { e +% self.code } }
//| with t = Fail(1) { shield { mv.readable() }; t.throw(6) }
