//! The corpus-wide sweeps of the incremental check, one case per worker (`harness = false` over
//! `common::run_cases`): each case compares a reused check with a cold one on one corpus,
//! surface or mutation-seed program, and is named `<check>::<program>`. A checker mutant changes
//! both sides alike, so the mutation pass runs `--test incremental` and not this binary
//! (mutants/src/compile.rs `TARGETS`); `check` and `land` run it, and `scripts/harness.py lint`
//! keeps corpus loops out of the `incremental` target (decision 4753).
//!
//! Env: `WEIR_INC_MUTANTS=<n>` mutation edits per seed program (2), `WEIR_INC_SEED=<s>` the
//! `s`-th group of `n` (0).

#[path = "../common/mod.rs"]
mod common;
#[path = "../mutator/mod.rs"]
mod mutator;

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::OnceLock;

use common::env_num;
use common::incremental::{Shown, edit, edit_cold, func, insert_in, readers, same};
use mutator::{Applied, Mut, Op, Rng, Seed};
use weir::Analysis;
use weir::check::{Rule, Summary, UnitName};
use weir::syntax::Program;

/// Mutants per seed program; `WEIR_INC_MUTANTS` overrides it, `WEIR_INC_SEED` picks other ones.
const MUTANTS: u64 = 2;

/// A sweep's check of one program.
enum Check {
    /// `programs[i]`, re-checked unchanged.
    Unchanged(usize),
    /// `programs[i]`'s rounds against a cold check.
    Const(usize),
    /// `programs[i]` with a dead `let` in its first and last user function.
    Body(usize),
    /// A surface program shifted down by a line.
    Shift(PathBuf),
    /// Mutation-fuzzer edit `k` of `seeds[i]`.
    Mutant(usize, u64),
}

struct Case {
    name: String,
    check: Check,
}

/// What the cases read, loaded once.
struct Sweep {
    programs: Vec<common::CorpusProgram>,
    seeds: Vec<Seed>,
    /// Each seed printed, on its first mutant's use.
    befores: Vec<OnceLock<String>>,
}

/// The (rule, line) set of `an`'s diagnostics.
fn rule_lines(an: &Analysis) -> BTreeSet<(Rule, u32)> {
    let sm = an.sources();
    (an.report().expect("parses").diags.iter())
        .map(|d| (d.rule, sm.loc(d.span).line))
        .collect()
}

/// `an`'s published summaries but those of function `f`'s instance.
fn other_summaries(an: &Analysis, f: &str) -> Vec<(UnitName, Summary)> {
    let own = func(f);
    (an.report().expect("parses").summaries.iter())
        .filter(|(unit, _)| *unit != own)
        .cloned()
        .collect()
}

/// Re-checking an unchanged program reuses every check, and runs none.
fn an_unchanged_program_reuses_every_check(name: &str, src: &str) -> Result<(), String> {
    let run = edit_cold(name, src, src)?;
    match run.rechecked.is_empty() {
        true => Ok(()),
        false => Err(format!("rechecked {:?}", run.rechecked)),
    }
}

/// The check of a program with `const`s reuses its evaluation rounds' checks, each of the
/// program with the values found by then (`check::Prior::Filled`): it equals a cold check.
fn a_const_program_reusing_its_rounds_equals_a_cold_check(
    name: &str,
    src: &str,
) -> Result<(), String> {
    let an = Analysis::new(name, src);
    let Ok(prog) = an.program() else {
        return Ok(());
    };
    if prog.consts.is_empty() {
        return Ok(());
    }
    let cold = weir::check::report(prog, None, None).expect("uncancellable");
    same(&Shown::of(&cold, prog), an.report().expect("parses"), prog)
}

/// A dead `let` right after the `{` of a function's body, on the same line, leaves the (rule,
/// line) set and every other instance's published summary equal by the rounds' own cutoff
/// (`Summary`'s equality), although it moves every later byte of the file: summaries hold spans
/// relative to their item (decision 324). The incremental check equals a cold check and reruns
/// only that function's instance and readers of its summary, whose provenance spans moved.
/// Tried on the first and the last user function of every corpus case.
fn a_body_edit_rechecks_its_instance_and_readers_only(name: &str, src: &str) -> Result<(), String> {
    let an = Analysis::new(name, src);
    let Ok(prog) = an.program() else {
        return Ok(());
    };
    let user: Vec<&str> = (prog.fns.iter())
        .filter(|f| common::user(f.span))
        .map(|f| f.name.as_str())
        .collect();
    let picks: BTreeSet<String> = (user.first().into_iter().chain(user.last()))
        .map(|f| f.to_string())
        .collect();
    let fresh = (0..)
        .map(|i| format!("_e{i}"))
        .find(|n| !src.contains(n.as_str()))
        .expect("a fresh name");
    // `reanalyse` consumes the analysis it reuses: the first pick takes `an`.
    let mut first = Some(an);
    for f in &picks {
        let an = first.take().unwrap_or_else(|| Analysis::new(name, src));
        let edited = insert_in(&an, src, f, &format!("let {fresh} = 0;"));
        let (lines, others) = (rule_lines(&an), other_summaries(&an, f));
        let run = edit(an, name, src, &edited).map_err(|e| format!("`{f}`: {e}"))?;
        let cold = run.cold.as_ref().expect("an edit that changed the program");
        let moved = rule_lines(cold);
        if lines != moved {
            return Err(format!(
                "editing `{f}` moved diagnostics: {lines:?} -> {moved:?}"
            ));
        }
        let after = other_summaries(cold, f);
        if let Some((a, _)) = others.iter().zip(&after).find(|(a, b)| a != b) {
            return Err(format!("editing `{f}` changed the summary of {}", a.0));
        }
        if others.len() != after.len() {
            return Err(format!(
                "{} other instances, {} after editing `{f}`",
                others.len(),
                after.len()
            ));
        }
        let own = func(f);
        let may = readers(&run.reads, std::slice::from_ref(&own));
        if let Some(r) = run.rechecked.iter().find(|r| !may.contains(*r)) {
            return Err(format!("editing {own} rechecked {r}"));
        }
    }
    Ok(())
}

/// A surface program shifted down by a line reuses every check, and its diagnostics, rendered
/// through the shifted program's item anchors, are a cold check's: an elaborated item's spans
/// count from the surface item it comes from (surface.md §1), so a language server's edit above
/// an item rechecks nothing of it and still places its diagnostics.
fn a_surface_line_shift_reuses_every_check(path: &Path) -> Result<(), String> {
    let loader = weir::package::FsLoader;
    let shown = |an: &Analysis| {
        (an.report().ok()).map(|r| {
            (r.diags.iter())
                .map(|d| an.sources().show(d).to_string())
                .collect::<Vec<_>>()
        })
    };
    let name = path.display().to_string();
    let src = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
    let an = Analysis::new_surface(&name, &src, &loader);
    if an.report().is_err() {
        return Ok(());
    }
    let shifted = format!("\n{src}");
    let warm = (an
        .reanalyse(&name, &shifted, &loader, Default::default(), None)
        .ok())
    .expect("uncancelled");
    let cold = Analysis::new_surface(&name, &shifted, &loader);
    if shown(&warm) != shown(&cold) {
        return Err(format!(
            "reanalysed {:?}, cold {:?}",
            shown(&warm),
            shown(&cold)
        ));
    }
    let rechecked = &warm.report().expect("elaborated").rechecked;
    match rechecked.is_empty() {
        true => Ok(()),
        false => Err(format!("rechecked {rechecked:?}")),
    }
}

/// Mutant `k` of seed `i`: one or two mutation-fuzzer operators applied.
fn mutant(seeds: &[Seed], i: usize, k: u64) -> Option<(Vec<Applied>, Program)> {
    let mut rng = Rng::new((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ k);
    let mut p = seeds[i].parsed().prog.clone();
    let n = 1 + usize::from(rng.chance(50));
    let mut m = Mut::new(rng, seeds);
    let ops = mutator::mutate(&mut p, &mut m, n, &Op::ALL);
    (!ops.is_empty()).then_some((ops, p))
}

/// The mutation fuzzer's edits, applied to the printed seed: the incremental check equals a
/// cold one, and, when the declarations outside bodies are unchanged and some check was reused,
/// it reruns only checks of edited instances, of instances first reached, and of instances that
/// read one, transitively. (A `const` program's report reuses the checks its evaluation ran, so
/// reuse alone does not show that the declarations are unchanged.)
fn mutation_edits_equal_a_cold_check(sw: &Sweep, i: usize, k: u64) -> Result<(), String> {
    let Some((ops, p)) = mutant(&sw.seeds, i, k) else {
        return Ok(());
    };
    let name = &sw.seeds[i].name;
    let before = sw.befores[i].get_or_init(|| weir::print::program(&sw.seeds[i].parsed().prog));
    let after = weir::print::program(&p);
    let fail = |e: String| {
        let stem = format!("{}-{k}", name.replace('/', "-"));
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("target/incremental-failures");
        let _ = std::fs::create_dir_all(&dir);
        let _ = std::fs::write(dir.join(format!("{stem}.before.w")), before);
        let _ = std::fs::write(dir.join(format!("{stem}.after.w")), &after);
        let ops: Vec<String> = ops.iter().map(ToString::to_string).collect();
        format!(
            "{} ({e}; target/incremental-failures/{stem}.*)",
            ops.join(", ")
        )
    };
    let run = edit_cold(name, before, &after).map_err(fail)?;
    if run.reused == 0 || !run.same_declarations {
        return Ok(());
    }
    let changed: Vec<UnitName> = (run.edited.iter().chain(&run.reached)).cloned().collect();
    let may = readers(&run.reads, &changed);
    match run.rechecked.iter().find(|r| !may.contains(*r)) {
        Some(r) => Err(fail(format!(
            "rechecked {r}, which reads none of the edited {:?}",
            run.edited
        ))),
        None => Ok(()),
    }
}

impl Sweep {
    fn run(&self, check: &Check) -> Result<(), String> {
        let corpus = |i: usize| (&*self.programs[i].name, &*self.programs[i].src);
        match check {
            &Check::Unchanged(i) => {
                let (name, src) = corpus(i);
                an_unchanged_program_reuses_every_check(name, src)
            }
            &Check::Const(i) => {
                let (name, src) = corpus(i);
                a_const_program_reusing_its_rounds_equals_a_cold_check(name, src)
            }
            &Check::Body(i) => {
                let (name, src) = corpus(i);
                a_body_edit_rechecks_its_instance_and_readers_only(name, src)
            }
            Check::Shift(path) => a_surface_line_shift_reuses_every_check(path),
            &Check::Mutant(i, k) => mutation_edits_equal_a_cold_check(self, i, k),
        }
    }
}

fn main() -> ExitCode {
    let sel = common::Selection::from_args();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let programs = common::programs();
    // The seed programs of the mutation fuzzer (`tests/mutate.rs`).
    let seeds = mutator::load_seeds(|_, _| true);
    let mut cases = Vec::new();
    let corpus = [
        (
            "an_unchanged_program_reuses_every_check",
            Check::Unchanged as fn(usize) -> Check,
        ),
        (
            "a_const_program_reusing_its_rounds_equals_a_cold_check",
            Check::Const,
        ),
        (
            "a_body_edit_rechecks_its_instance_and_readers_only",
            Check::Body,
        ),
    ];
    for (check, of) in corpus {
        for (i, p) in programs.iter().enumerate() {
            let name = format!("{check}::{}", p.name);
            cases.push(Case { name, check: of(i) });
        }
    }
    let shifted = (["tests/surface/accept", "tests/surface/reject"].iter())
        .flat_map(|d| common::case_files_ext(root, d, "weir"))
        .chain(common::surface_example_files());
    for path in shifted {
        let shown = path.strip_prefix(root).unwrap_or(&path).display();
        let name = format!("a_surface_line_shift_reuses_every_check::{shown}");
        cases.push(Case {
            name,
            check: Check::Shift(path),
        });
    }
    let n = env_num("WEIR_INC_MUTANTS").unwrap_or(MUTANTS);
    let from = env_num("WEIR_INC_SEED").unwrap_or(0) * n;
    for (i, s) in seeds.iter().enumerate() {
        for k in from..from + n {
            let name = format!("mutation_edits_equal_a_cold_check::{}#{k}", s.name);
            cases.push(Case {
                name,
                check: Check::Mutant(i, k),
            });
        }
    }
    cases.retain(|c| sel.selects(&c.name));
    if sel.listed(cases.iter().map(|c| c.name.as_str())) {
        return ExitCode::SUCCESS;
    }
    let befores = seeds.iter().map(|_| OnceLock::new()).collect();
    let sweep = Sweep {
        programs,
        seeds,
        befores,
    };
    let unblessed = None::<fn(&Case) -> _>;
    let (pass, fail) = common::run_cases(&cases, |c| &c.name, unblessed, |c| sweep.run(&c.check));
    println!("\nincremental sweep: {pass} passed, {fail} failed");
    match fail {
        0 => ExitCode::SUCCESS,
        _ => ExitCode::FAILURE,
    }
}
