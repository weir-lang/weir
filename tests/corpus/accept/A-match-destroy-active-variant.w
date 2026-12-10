// corpus.md §5.T A-match-destroy-active-variant ✅ `destroy` on an enum runs only the active variant's payload glue
//~ OUTCOME value 0
//~ TRACE g1
struct G1: destruct { n: Int } drop { event("g1") }
struct G2: destruct { n: Int } drop { event("g2") }
enum E: destruct { First(G1), Second(G2), Third }
fn main() -> Int {
    let e1 = First(G1 { n: 1 });
    let e2 = Third;
    destroy e1;
    destroy e2;
    0
}
