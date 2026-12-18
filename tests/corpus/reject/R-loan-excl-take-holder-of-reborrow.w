// corpus.md §5.S.4 R-loan-excl-take-holder-of-reborrow ❌ R-Loan: `&mut www` taken while `p = &(***www).x`, a shared loan taken through `www`'s `&mut`s, is live: an exclusive take ends every live loan of an overlapping place but those its path goes through and those the storage holds itself, so putting both in one struct uses an ended loan (R-Loan clause 14; decision 15302)
// The R-Loan text differential (backlog L29 item 57) found no case deciding clause 14's freeze on an exclusive take: every decision 13710 case hands the holder to a writer. Rust refuses its twin (E0502). It runs clean unchecked: the case pins the rule, no monitor.
//~ ERROR R-Loan @12
struct Pt: forget copy { x: Int, y: Int }
struct K: forget { w: &mut &mut &mut &mut Pt, p: &Int }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let w = &mut o;
    let ww = &mut w;
    let www = &mut ww;
    let p = &(***www).x;
    let k = K { w: &mut www, p: p };
    *k.p
}
