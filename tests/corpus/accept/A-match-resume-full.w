// corpus.md §5.T A-match-resume-full ✅ Acontinuation wrapped in an enum is matched and resumed in every arm
//~ OUTCOME value 7
//~ TRACE resumed
enum MaybeK: linear { Full(Cont[Int, once]), Empty }
effect Ask { once op ask() -> Int; }
handler S for Ask {
    once ask() cont k {
        let m = Full(k);
        match m { Full(c) => { event("resumed"); resume c(7) }, Empty => 0 }
    }
}
fn main() -> Int { with s = S { s.ask() } }
