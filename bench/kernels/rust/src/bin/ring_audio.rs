// ring_audio: the Weir kernel's twin. An oscillator accumulates into a ring of
// 4096 `i32` samples, one 256-sample period at a time, then the ring is summed.

const RING: usize = 4096;
const PERIOD: usize = 256;
const PERIODS: u64 = 8_000_000;

struct Osc {
    phase: i32,
    inc: i32,
    gain: i32,
}

// Accumulate one period into `out`.
fn render(s: &mut Osc, out: &mut [i32]) {
    for i in 0..out.len() {
        s.phase = s.phase.wrapping_add(s.inc);
        out[i] = out[i].wrapping_add(s.phase.wrapping_mul(s.gain));
    }
}

fn main() {
    let mut osc = Osc { phase: 0, inc: 3, gain: 5 };
    let mut ring = vec![0i32; RING];
    let mut w: usize = 0;
    for _ in 0..PERIODS {
        render(&mut osc, &mut ring[w..w + PERIOD]);
        w += PERIOD;
        if w == RING {
            w = 0;
        }
        osc.inc = osc.inc.wrapping_add(1);
    }
    let total = ring.iter().fold(0i64, |t, &x| t.wrapping_add(i64::from(x)));
    println!("outcome: value {total}");
}
