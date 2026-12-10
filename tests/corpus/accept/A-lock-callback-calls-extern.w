// corpus.md §5.V A-lock-callback-calls-extern ✅ R-Envelope
// R-lock-callback-calls-dyn's neighbour: an extern's body is checked, so its summary says it reaches no scheduling point and a `with_lock` callback may call it (R-Envelope clause 8; decision 3640).
//~ EVERY value 4
extern "C" fn dsp_mix(n: Int) -> Int with {} { n +% 1 }
fn main[l: Lock]() -> Int {
    let m = mutex(1);
    let a = l.with_lock(&m, |p: &mut Int| -> Int { *p = dsp_mix(*p); *p });
    a +% l.with_lock(&m, |p: &mut Int| -> Int { *p })
}
