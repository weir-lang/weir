//! The page's engine as `just playground-engine` makes it, by `selfhost/wasm.weir` at `-Os` of
//! `selfhost/play.weir`: V8 takes the module, and it answers what the self-hosted `weir` does
//! (playground/smoke.mjs) for every sixtieth of the page's programs. The other suites judge that
//! back end by programs of a few functions; this one is the whole front end, checker and
//! interpreter.
//!
//! Needs `node`, as a landing's `node --test playground/` does.

mod common;
#[path = "common/selfhost.rs"]
mod selfhost;

use std::path::Path;
use std::process::Command;

use common::Scratch;

fn done(cmd: &mut Command) -> String {
    let out = cmd
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .output()
        .expect("run it");
    let said = String::from_utf8_lossy(&out.stdout).into_owned();
    assert!(
        out.status.success(),
        "{cmd:?}: {}\n{said}{}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    said
}

#[test]
fn the_page_s_engine_answers_as_weir_does() {
    let play = Path::new(env!("CARGO_MANIFEST_DIR")).join("playground/web/play");
    let dir = Scratch::new("selfhost-wasm");
    let module = dir.join("play.wasm");
    done(
        Command::new(selfhost::ASM.program("wasm"))
            .args(["-Os", "selfhost/play.weir", "-o"])
            .arg(&module),
    );
    // Where the page has them (.gitignore), as the recipe leaves them.
    std::fs::copy("selfhost/wasm/host.js", play.join("host.js")).expect("copy the host's side");
    done(
        Command::new("node")
            .arg("playground/freeze.mjs")
            .arg(&module)
            .arg(play.join("weir.wasm")),
    );
    let said = done(
        Command::new("node")
            .arg("playground/smoke.mjs")
            .env("WEIR", selfhost::ASM.program("weir"))
            .env("WEIR_SMOKE_STEP", "60")
            .env("WEIR_SMOKE_JOBS", common::jobs().to_string()),
    );
    println!("{said}");
}
