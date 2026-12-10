// corpus.md §5.K.8 R-abort-skips-consume-cancel ❌ R-Linear

// The abort to `Stop` skips `discard v` (linear monitor). The abort to `Stop` skips `discard v`, so `v` is consumed on only one path out of the `with`.
//~ ERROR R-Linear @11
//~ UNCHECKED violation linear
struct Tok: linear { n: Int }
effect Park { once op park() -> Unit; }
handler Stop for Park { once park() cont k { cancel k } }
fn main() -> Int {
    let v = Tok { n: 1 };
    with p = Stop { p.park(); discard v; };
    0
}
//| with p = Stop { p.park(); discard v; };
