//! What the AFL targets share: their argument parsing, their input loop and AFL++'s coverage
//! map. Built by `cargo afl build` (`cfg(fuzzing)`) a target runs afl-fuzz's loop; built plainly
//! (`afl.sh`'s replay build, `--cfg no_fuzzing`) it judges stdin once, without instrumentation.

use std::process::exit;
// The replay build calls nothing of afl's, which the crate still depends on for `cargo afl build`.
#[cfg(not(fuzzing))]
use afl as _;

/// Judges each input with `judge`: afl-fuzz's persistent loop, a panic aborting, under
/// `cfg(fuzzing)`; otherwise stdin, once.
pub fn each_input(judge: impl FnMut(&[u8]) + std::panic::RefUnwindSafe) {
    #[cfg(fuzzing)]
    afl::fuzz(true, judge);
    #[cfg(not(fuzzing))]
    {
        let mut judge = judge;
        let mut data = Vec::new();
        if let Err(e) = std::io::Read::read_to_end(&mut std::io::stdin(), &mut data) {
            eprintln!("stdin: {e}");
            exit(2)
        }
        judge(&data)
    }
}

/// The target's arguments parsed by `parse`, or its usage and exit status 2.
pub fn args<T>(usage: &str, parse: impl FnOnce(&[String]) -> Option<T>) -> T {
    let args: Vec<String> = std::env::args().skip(1).collect();
    parse(&args).unwrap_or_else(|| {
        eprintln!("usage: {usage}");
        exit(2)
    })
}

/// AFL++'s shared coverage map, present only while afl-fuzz runs the target: outside it the
/// runtime's map is its small built-in one, which `forget` would overrun.
pub struct CoverageMap(());

impl CoverageMap {
    pub fn attached() -> Option<CoverageMap> {
        (cfg!(fuzzing) && std::env::var_os("__AFL_SHM_ID").is_some()).then_some(CoverageMap(()))
    }

    /// Clears what the current input covered, so afl-fuzz finds nothing new in it and never
    /// queues it.
    pub fn forget(&self) {
        #[cfg(fuzzing)]
        {
            unsafe extern "C" {
                static __afl_area_ptr: *mut u8;
                static __afl_cov_map_size: u32;
            }
            // SAFETY: a `CoverageMap` exists only under afl-fuzz (`__AFL_SHM_ID` set), where the
            // runtime attached the shared map of at least `__afl_cov_map_size` bytes before the
            // first input ran; both globals are written only during that setup.
            unsafe { std::ptr::write_bytes(__afl_area_ptr, 0, __afl_cov_map_size as usize) }
        }
    }
}
