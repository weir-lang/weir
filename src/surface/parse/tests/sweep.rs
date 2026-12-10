//! The parser's corpus-wide sweeps, over every Core W and surface program in the repository.
//! They pin `src/surface`, which the mutation pass does not examine, so it skips this module
//! (`--skip=sweep::`, .cargo/mutants.toml) and `check` runs it (decision 4753).

use std::path::Path;

use super::super::parse;
use super::FILE;

fn collect_files(dir: &Path, ext: &str, out: &mut Vec<(String, String)>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<_> = entries.filter_map(|e| e.ok().map(|e| e.path())).collect();
    paths.sort();
    for p in paths {
        if p.is_dir() {
            collect_files(&p, ext, out);
        } else if p.extension().and_then(|s| s.to_str()) == Some(ext)
            && let Ok(text) = std::fs::read_to_string(&p)
        {
            out.push((p.display().to_string(), text));
        }
    }
}

#[test]
fn lossless_on_all_repo_files_and_samples() {
    let mut files = Vec::new();
    collect_files(Path::new("tests/corpus"), "w", &mut files);
    collect_files(Path::new("examples"), "w", &mut files);
    collect_files(Path::new("tests/surface"), "weir", &mut files);
    assert!(!files.is_empty());

    let extra_samples = [
        "",
        "   // comment only\n",
        "\u{feff}fn main() -> Int { 1 }\n",
        "fn broken( { let x = ; @@@ \"unterminated\n fn ok() {}",
    ];
    for (i, s) in extra_samples.iter().enumerate() {
        files.push((format!("sample_{i}"), (*s).to_string()));
    }

    for (name, text) in &files {
        let (cst, _errs) = parse(FILE, text);
        assert_eq!(cst.text(text), *text, "lossless check failed for {name}");
    }
}

/// Loads no module: robustness inputs are single files.
struct NoModules;

impl crate::surface::Loader for NoModules {
    fn load(&self, _: &Path) -> Option<String> {
        None
    }
}

/// `f` over `items` on every core; a panic in `f` propagates once the workers have stopped.
fn par_each<T: Sync>(items: &[T], f: impl Fn(usize, &T) + Sync) {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let workers = std::thread::available_parallelism().map_or(1, |n| n.get());
    std::thread::scope(|s| {
        let handles: Vec<_> = (0..workers.min(items.len()))
            .map(|_| {
                s.spawn(|| {
                    loop {
                        let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some(item) = items.get(i) else { break };
                        f(i, item);
                    }
                })
            })
            .collect();
        for h in handles {
            h.join().unwrap_or_else(|p| std::panic::resume_unwind(p));
        }
    });
}

/// How many tests `truncations_and_mutations` is split over.
const SLICES: usize = 4;

/// Prefixes of every program, and mutants of every surface program, whose index is `slice`
/// modulo `SLICES`, so the slices' tests share the work.
fn truncations_and_mutations(slice: usize) {
    let mut files = Vec::new();
    collect_files(Path::new("tests/corpus"), "w", &mut files);
    collect_files(Path::new("examples"), "w", &mut files);
    let mut surface = Vec::new();
    collect_files(Path::new("tests/surface"), "weir", &mut surface);
    collect_files(Path::new("examples"), "weir", &mut surface);
    files.extend(surface.iter().cloned());
    let mine = |i: usize| i % SLICES == slice;

    // About forty prefixes per file: parsing stays lossless wherever the text stops.
    par_each(&files, |i, (name, text)| {
        if !mine(i) {
            return;
        }
        let step = (text.len() / 40).max(1);
        let ends = (text.char_indices().map(|(i, _)| i))
            .filter(|i| i % step == 0)
            .chain(std::iter::once(text.len()));
        for end in ends {
            let prefix = &text[..end];
            let (cst, _) = parse(FILE, prefix);
            assert_eq!(cst.text(prefix), prefix, "prefix of {name} at {end}");
        }
    });
    // Deterministic byte mutations of every surface program; a mutant that still parses is
    // elaborated, which must report, never panic.
    let replacements: &[u8] = b"{}()[];:,.<>+-*/%=!&|?\"'aA0_ \n#";
    par_each(&surface, |i, (name, text)| {
        if !mine(i) || text.is_empty() {
            return;
        }
        // Seeded by the file's index, so a file's mutants do not depend on scheduling.
        let mut rng: u64 =
            0x9e37_79b9_7f4a_7c15 ^ (i as u64 + 1).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let mut next_u64 = || {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };
        for _ in 0..6 {
            let mut bytes = text.as_bytes().to_vec();
            let edits = (next_u64() % 3) + 1;
            for _ in 0..edits {
                let pos = (next_u64() as usize) % bytes.len();
                bytes[pos] = replacements[(next_u64() as usize) % replacements.len()];
            }
            let Ok(mutated) = String::from_utf8(bytes) else {
                continue;
            };
            let (cst, errors) = parse(FILE, &mutated);
            assert_eq!(cst.text(&mutated), mutated);
            if errors.is_empty() {
                let run = std::panic::catch_unwind(|| {
                    let mut sm = crate::syntax::SourceMap::default();
                    crate::surface::elaborate(
                        "mutant.weir",
                        &mutated,
                        &crate::package::Std(&NoModules),
                        &mut sm,
                        Default::default(),
                    )
                });
                assert!(
                    run.is_ok(),
                    "elaboration panicked on a mutant of {name}:\n{mutated}"
                );
            }
        }
    });
}

#[test]
fn prefix_truncations_and_mutations_never_panic_0() {
    truncations_and_mutations(0);
}

#[test]
fn prefix_truncations_and_mutations_never_panic_1() {
    truncations_and_mutations(1);
}

#[test]
fn prefix_truncations_and_mutations_never_panic_2() {
    truncations_and_mutations(2);
}

#[test]
fn prefix_truncations_and_mutations_never_panic_3() {
    truncations_and_mutations(3);
}
