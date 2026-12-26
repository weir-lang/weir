// libm's `fmod` (a `frem`) of 7.5 plus the first argument's length in its bits, which no
// optimisation can fold: answers 0 when it is 1.5.
// Replaces tests/native/startup.rs `MATH`.
fn main[e: Env]() -> Int {
    let b: Array[8] u8 = array_repeat(0u8, 8);
    let n = match e.arg(0usize, array_view_mut(&mut b)) { Ok(k) => k, Err(x) => 0usize };
    let s = ffrom_bits<f64>(4620130267728707584u64 +% from<usize, u64>(n));
    if fto_bits(frem(s, 2.0)) == 4609434218613702656u64 { 0 } else { 1 }
}

//> outcome: value 0
//> trace:
