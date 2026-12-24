// corpus.md §5.L.4 R-closure-fact-lent-nested ❌ R-EntryFact (R-OverflowFact clause 10): a closure handed on from inside another tests a local lent `&mut` outside both, then writes it through the borrow, held in a struct or in a handler's state
//~ ERROR R-EntryFact @14
//~ ERROR R-EntryFact @21
//~ UNCHECKED violation fact
struct H: forget { p: &mut Int }
effect W { tail op wr() -> Unit; }
handler Wr(mut p: &mut Int) for W { tail wr() { *self.p = 9; } }
fn need(n: Int) -> Int requires n < 4 { 1 }
fn ap(f: fn() -> Int) -> Int { f() }

fn held() -> Int {
    let i = 0;
    let h = H { p: &mut i };
    ap(|| -> Int { ap(|| -> Int { if i < 4 { *h.p = 9; need(i) } else { 0 } }) })
}

fn state() -> Int {
    let i = 0;
    with w = Wr(&mut i) {
        let f = || -> Int {
            if i < 4 { w.wr(); need(i) } else { 0 }
        };
        ap(|| -> Int { ap(f) })
    }
}

fn main() -> Int { held() +% state() }
