// corpus.md §5.T A-enum-destroy-caps-active-variant ✅ R-DropRow clause 9: `destroy[fr] e` of an enum gives the active `B`'s `H2` the `Log` in scope, since `fr` holds none
// Was R-DropRow while `caps` replaced lexical lookup for a type with no destructor of its own (decision 1122); `caps` now come first and scope after (decision 2160).
//~ OUTCOME value 0
//~ TRACE log
effect Log { tail op log(n: Int) -> Unit; }
handler Ev for Log { tail log(n: Int) { event("log") } }
struct H1: destruct { x: Int } drop[f: Free] { () }
struct H2: destruct { n: Int } drop[l: Log] { l.log(self.n) }
enum E: destruct { A(H1), B(H2) }
fn main[fr: Free]() -> Int {
    with l = Ev {
        let e = B(H2 { n: 1 });
        destroy[fr] e;
    };
    0
}
