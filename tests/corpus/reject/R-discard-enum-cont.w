// corpus.md §5.T R-discard-enum-cont ❌ R-Linear
//~ ERROR R-Linear @7
//~ UNCHECKED violation resume
enum MaybeK: linear { Full(Cont[Unit, once]), Empty }
effect Park { once op park() -> Unit; }
handler S for Park {
    once park() cont k { let m = Full(k); discard m }
}
fn main() -> Unit { with p = S { p.park() } }
