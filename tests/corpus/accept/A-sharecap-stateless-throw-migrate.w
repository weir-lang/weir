// corpus.md §5.L.6 A-sharecap-stateless-throw-migrate ✅ R-ShareCap: a handler with no fields has no state its clauses could see, so its exclusive token is portable: held across a `strict` migration, in `main` and through a private function whose `io` migrates (as `std::fs`'s `Fs`) and whose `t` inference bounds `portable` (decision 6125)
// `Fail` declares no fields. `t` is live across `io.readable()`, an S edge of the `strict` `WorkStealing`, and performed after it, maybe on another thread (R-ShareCap clause 1, R-Migrate); `write` holds its `t` across `io`'s S edge, so inference bounds it `portable`, which `Fail` meets (R-Bound). The user's shape: a stateless `Throw` handler around file I/O (round r6110).
//~ OUTCOME value 10
handler Fail for Throw<Int> { raise throw(e: Int) { e } }
fn write[t: Throw<Int>, io: Io migrates](n: Int) -> Int { io.readable(); if n < 0 { t.throw(n) } else { n } }
fn main() -> Int {
    with t = Fail {
        with io = WorkStealing { io.readable() };
        let a = with io = WorkStealing { write[t, io](3) };
        let b = with u = Fail { with io = WorkStealing { write[u, io](0 -% 7) } };
        a -% b
    }
}
//| handler Fail for Throw<Int> { raise fn throw(e: Int) { e } }
//| fn write(n: Int) -> Int with t: Throw<Int>, io: Io migrates { io.readable(); if n < 0 { t.throw(n) } else { n } }
