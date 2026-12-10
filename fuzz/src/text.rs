//! AFL target over program text, as an editor sends it to `weir lsp`. The input is `after`, or
//! `before NUL after`: an edit from `before` to `after`. It aborts on a panic anywhere (parse,
//! elaboration, check, `weir fmt`, run) or when
//! - `after` checks clean and an explored `coin()` path trips a monitor or runs unconformed
//!   (an `unsafe` block's own obligations aside, core.md §8.20);
//! - a surface `after` breaks a `weir fmt` invariant (`common::fmt::breaks`);
//! - `before`'s analysis reanalysed to `after` reports otherwise than a cold check of `after`.
//!
//! `text <weir|w>`: surface or Core W text. Modules load from nowhere (`NoFiles`); `use std::…`
//! reaches the embedded std. Replay a crash with `fuzz/target/release/text <weir|w> < <crash>`.

#[path = "../../tests/common/mod.rs"]
mod common;
#[path = "../../tests/generator/mod.rs"]
#[allow(dead_code)]
mod generator;
#[allow(dead_code)] // `CoverageMap`: only `generate` steers its feedback by the verdict
mod shared;

use common::incremental::{Shown, same};
use common::on_big_stack;
use generator::judge::{Oracle, check_explore, explore, owes_user_unsafe};
use weir::Analysis;
use weir::surface::NoFiles;

#[derive(Clone, Copy)]
enum Syntax {
    Surface,
    Core,
}

impl Syntax {
    fn path(self) -> &'static str {
        match self {
            Syntax::Surface => "fuzz.weir",
            Syntax::Core => "fuzz.w",
        }
    }

    fn analyse(self, src: &str) -> Analysis {
        match self {
            Syntax::Surface => Analysis::new_surface(self.path(), src, &NoFiles),
            Syntax::Core => Analysis::new(self.path(), src),
        }
    }
}

/// Why `input` is a bug, if it is.
fn oracle(syntax: Syntax, input: &str) -> Result<(), String> {
    let (before, after) = match input.split_once('\0') {
        Some((before, after)) => (Some(before), after),
        None => (None, input),
    };
    let cold = syntax.analyse(after);
    match check_explore(&cold, explore) {
        Err(_) | Ok(Oracle::Rejected(_) | Oracle::Explored(_)) => {}
        Ok(Oracle::Unsound(f)) => return Err(format!("unsound: {f}")),
        Ok(Oracle::Stopped { run, .. }) if owes_user_unsafe(&cold, &run) => {}
        Ok(Oracle::Stopped {
            failure,
            coins,
            run,
        }) => {
            let shown = cold.sources().show(&run);
            return Err(format!("unsound: {failure}: {shown} (coin: {coins})"));
        }
    }
    if let Syntax::Surface = syntax {
        common::fmt::breaks(syntax.path(), after, &NoFiles)?;
    }
    let Some(before) = before else {
        return Ok(());
    };
    let prev = syntax.analyse(before);
    // Computed, so the incremental check has checks to reuse.
    let _ = prev.report();
    let Ok(warm) = prev.reanalyse(syntax.path(), after, &NoFiles, Default::default(), None) else {
        unreachable!("uncancellable");
    };
    match (cold.report(), warm.report()) {
        (Ok(c), Ok(w)) => same(
            &Shown::of(c, cold.program().expect("checked")),
            w,
            warm.program().expect("checked"),
        ),
        (Err(_), Err(_)) => Ok(()),
        (Ok(_), Err(_)) | (Err(_), Ok(_)) => {
            Err("the cold analysis and the incremental one disagree on parsing".into())
        }
    }
    .map_err(|e| format!("reanalysed from `before`, not a cold check: {e}"))
}

fn main() {
    let syntax = shared::args("text <weir|w>", |a| match a {
        [s] if s == "weir" => Some(Syntax::Surface),
        [s] if s == "w" => Some(Syntax::Core),
        _ => None,
    });
    shared::each_input(|data: &[u8]| {
        let input = String::from_utf8_lossy(data).into_owned();
        on_big_stack(move || {
            if let Err(e) = oracle(syntax, &input) {
                panic!("{e}\n--- input:\n{input}");
            }
        });
    });
}
