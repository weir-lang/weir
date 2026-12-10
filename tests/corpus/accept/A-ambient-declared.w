// corpus.md §5.G A-ambient-declared ✅

//~ OUTCOME value 3
extern "C" fn dsp_mix(n: Int) -> Int with {} { n +% 1 }
fn cb(n: Int) -> Int within realtime { dsp_mix(n) }
fn main() -> Int { cb(2) }
//| extern "C" fn dsp_mix(a: *const f32, b: *mut f32, n: usize) with {};
//| fn cb(...) within realtime { unsafe { dsp_mix(a, b, n) } }
