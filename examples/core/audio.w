// audio: a real-time audio callback that bans allocation and
// moves destruction out of the callback.
//
// The setup thread fills an inbox of patches and makes a reclaimer (four slots,
// allocated at once) before the stream starts; both may allocate. The callback
// runs under `realtime`, whose ground excludes the heap and blocking, so the
// root heap's `Alloc` and `Free` cannot serve it: it pops a patch, swaps it into
// the synth with `replace`, retires the displaced patch into the reclaimer (a
// move into a slot it preallocated: no allocation, no lock, no destructor; the
// destructor runs when the setup thread destroys the reclaimer) and renders one
// period of eight `i16` samples into a `&mut` view of an inline array, which
// lives in the frame: no allocation for the output either. `RtFailsafe` makes
// a panic set a flag and halt, with no formatting and no allocation.
// `../audio.weir` is the same program in surface syntax.

// A patch owns drop glue, so retiring it is a real decision, not a no-op.
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop};
use std::retire::{Reclaimer, Reclaimer::new as reclaimer_new, Reclaimer::retire_or_abort as retire_or_abort};
use std::slice::{replace_at as slice_replace};
struct Patch: destruct { gain: i16 } drop { event("patch destroyed") }

// The synth owns its active patch by value; its glue destroys the patch.
struct Synth: destruct { patch: Patch, phase: i16 }

// One frame: the next phase, scaled by the patch's gain. Wrapping arithmetic
// performs nothing, so the callback's row stays inside `realtime`.
fn frame(s: &mut Synth, out: &mut Slice[_] i16, i: usize) -> Unit requires i < out.len {
    s.phase = s.phase +% 1i16;
    slice_replace<i16>(&mut *out, i, s.phase *% s.patch.gain);
}

// A period: one frame per slot of the output. A counted `for` reads `out.len`
// once and performs no `diverge`, so `render` fits `realtime` for any period.
fn render(s: &mut Synth, out: &mut Slice[_] i16) -> Unit {
    for i in 0..out.len {
        frame(s, &mut *out, i)
    }
}

// The callback: no allocation, no `Free`, no blocking. The displaced patch is
// retired by `retire_or_abort`, which halts through `pr` rather than allocating
// when no slot is free. It may panic: an empty period is a broken stream.
fn audio_callback[pn: Panic, pr: Process](s: &mut Synth, inbox: &mut Buf<Patch>, rc: &mut Reclaimer<Patch>, out: &mut Slice[_] i16) -> Unit within realtime {
    if out.len == 0 { pn.panic("empty period") } else { () };
    match buf_pop<Patch>(&mut *inbox) {
        Some(p) => { let old = replace(&mut s.patch, p); retire_or_abort<Patch>[pr](&mut *rc, old) },
        None => (),
    };
    render(s, out)
}

// The entry wrapper: a panic sets `at` and halts through `pr`. It runs within
// `realtime` too, so `at` and `pr` are known to stay inside the set.
fn audio_entry[at: Signal, pr: Process](s: &mut Synth, inbox: &mut Buf<Patch>, rc: &mut Reclaimer<Patch>, out: &mut Slice[_] i16) -> Unit within realtime {
    with h = RtFailsafe[at, pr] { audio_callback[h, pr](s, inbox, rc, out) }
}

fn main[al: Alloc, fr: Free, at: Signal, pr: Process]() -> Int {
    // setup thread: allocates freely
    let s = Synth { patch: Patch { gain: 2i16 }, phase: 0i16 };
    let inbox = buf_with_capacity<Patch>[al](1);
    buf_push<Patch>[al](&mut inbox, Patch { gain: 3i16 });
    let rc = reclaimer_new<Patch>[al](4usize);
    let out = array_repeat(0i16, 8usize);

    // one audio period: the callback swaps the patch in and renders eight frames
    audio_entry[at, pr](&mut s, &mut inbox, &mut rc, array_view_mut(&mut out));

    let total = 0;
    for j in 0usize..8usize { total = total +% from<i16, Int>(array_get(&out, j)) };
    // outside the callback: destroying the reclaimer runs the retired patch's destructor
    destroy rc;
    destroy inbox;
    destroy s;
    total
}

// `weir run examples/core/audio.w` prints:
//> outcome: value 108
//> trace: patch destroyed, patch destroyed
