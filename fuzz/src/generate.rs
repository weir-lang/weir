//! AFL target: the input bytes are a generator's choice sequence (`Bytes` source), so AFL's
//! coverage feedback steers which templates and checker paths the programs exercise. A
//! checker-accepted program that trips a monitor or runs unconformed, a checker or interpreter
//! panic, or an unparseable program aborts.
//!
//! `generate <full|io|kernel> <every|accepted>`: the generator (`generate`, `generate_io`,
//! `generate_kernel`), and the inputs whose coverage counts. Under `accepted` a program the
//! checker rejects leaves no coverage, so the queue holds accepted programs only: the soundness
//! oracle judges nothing else, and rejected programs, cheap new checker coverage, otherwise
//! crowd them out.
//!
//! Replay a crash with `WEIR_GEN_BYTES=<crash> cargo test --release --test generate` at the
//! repo root (with `WEIR_GEN_IO=only` for `io`, `WEIR_GEN_FRAGMENT=1` for `kernel`) to shrink it.

#[path = "../../tests/common/mod.rs"]
mod common;
#[path = "../../tests/generator/mod.rs"]
#[allow(dead_code)]
mod generator;
mod shared;

use common::on_big_stack;
use generator::io::generate_io;
use generator::judge::{Ask, Judged, Verdict, judge};
use generator::kernel::generate_kernel;
use generator::{Bytes, generate};
use shared::CoverageMap;

#[derive(Clone, Copy)]
enum Mode {
    Full,
    Io,
    Kernel,
}

impl Mode {
    fn generate(self, data: &[u8]) -> String {
        let src = Bytes::new(data);
        match self {
            Mode::Full => generate(src),
            Mode::Io => generate_io(src),
            Mode::Kernel => generate_kernel(src),
        }
    }
}

enum Feedback {
    Every,
    Accepted,
}

fn main() {
    let (mode, feedback) = shared::args("generate <full|io|kernel> <every|accepted>", |a| {
        let mode = match a.first()?.as_str() {
            "full" => Mode::Full,
            "io" => Mode::Io,
            "kernel" => Mode::Kernel,
            _ => return None,
        };
        let feedback = match a.get(1)?.as_str() {
            "every" => Feedback::Every,
            "accepted" => Feedback::Accepted,
            _ => return None,
        };
        (a.len() == 2).then_some((mode, feedback))
    });
    let forget = match feedback {
        Feedback::Every => None,
        Feedback::Accepted => CoverageMap::attached(),
    };
    shared::each_input(|data: &[u8]| {
        let data = data.to_vec();
        let rejected = on_big_stack(move || {
            let src = mode.generate(&data);
            match judge(&src, Ask::default()) {
                Err(e) => panic!("generator bug: {e}\n{src}"),
                Ok(Judged {
                    verdict: Verdict::Unsound(f),
                    ..
                }) => panic!("unsound: {f}\n{src}"),
                Ok(Judged { verdict, .. }) => matches!(verdict, Verdict::Rejected { .. }),
            }
        });
        if let (true, Some(map)) = (rejected, &forget) {
            map.forget();
        }
    });
}
