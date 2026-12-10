//! Mutant schemata [from Untch, Offutt and Harrold, "Mutation analysis using mutant schemata",
//! ISSTA 1993]: every mutated function becomes a `match` on the running mutant, one arm per mutant
//! and the original body as the default arm, so one build holds every mutant of a pass. The same
//! dispatch records what each test reaches, which is what selects a mutant's tests.
//!
//! What a mutant needs a test to evaluate is its `Reach`: the expression it changes (a `Site`)
//! where that expression is found and may be probed, else its function. The default arm wraps
//! each site in `at(hit(sid), expr)`, which marks the site before the expression is evaluated
//! (so `a && b`, whose operator is decided once `a` is, is marked even when `b` panics), keeps
//! the expression's temporaries where they were (call arguments are no temporary scope) and
//! returns its value. Soundness: a mutant's program differs from the unmutated one only in the
//! site's text, so a run that never starts evaluating the site executes the same code with the
//! same values as the unmutated run, step for step, and cannot observe the mutant; the recording
//! runs the unmutated program, so a test it does not see marking the site is one the mutant
//! cannot fail. This assumes, as the function-level reach did, that a test's run is
//! deterministic, and in addition that the mutant changes no type the rest of the function
//! infers (an operator keeps its operands' types; a deleted arm or field leaves the expression's
//! type as declared elsewhere). A site that cannot be probed falls back to its function: one in
//! a constant context (array lengths, `const` and `static` items, const blocks and generic
//! arguments, enum discriminants), a pattern or a macro's tokens, one whose probe does not
//! compile, and a whole-body replacement, which is reached when the function is entered.

use std::collections::BTreeMap;
use std::path::Path;

use syn::spanned::Spanned;
use syn::visit::Visit;

use crate::compile::CompileError;
use crate::inputs::Hasher;
use crate::list::{Mutant, Pos};

pub type Fid = u32;
/// A site's id: its index in `Plan::sites`.
pub type Sid = u32;

/// The module the generated code calls, written into the scratch tree beside `src/lib.rs`.
pub const RUNTIME_MODULE: &str = "__weir_mutants";

/// What a test must evaluate before it can observe a mutant.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Reach {
    /// Entering the function: a whole-body replacement, or a change whose site has no probe.
    Fn(Fid),
    /// Starting to evaluate the expression the mutant changes.
    Site(Sid),
}

/// How a mutated function is rewritten.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    /// `match enter(fid) { id => mutated body, …, _ => body }`.
    Arms,
    /// `{ let _ = enter(fid); body }`: reach is recorded; its operator and guard mutants are arms
    /// of their expression, the rest built one at a time.
    Probe,
    /// Untouched: its mutants are built one at a time and run every test.
    Bare,
}

pub struct FnPlan {
    pub file: usize,
    /// Byte range of the body, `{` to `}` inclusive.
    pub block: (usize, usize),
    pub mode: Mode,
    /// Why it is not `Arms`.
    pub why: Option<String>,
    pub mutants: Vec<usize>,
}

/// What a mutant changes, as cargo-mutants' genre names it, when that is an expression a probe
/// can wrap.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum SiteKind {
    /// `a OP b`, keyed by the operator.
    Binary,
    /// `!a`, `-a`, keyed by the operator.
    Unary,
    /// A match arm's guard.
    Guard,
    /// A match arm, deleted: its body is wrapped.
    Arm,
    /// A struct expression's field, deleted: its value is wrapped.
    Field,
}

impl SiteKind {
    fn of(genre: &str) -> Option<SiteKind> {
        Some(match genre {
            "BinaryOperator" => SiteKind::Binary,
            "UnaryOperator" => SiteKind::Unary,
            "MatchArmGuard" => SiteKind::Guard,
            "MatchArm" => SiteKind::Arm,
            "StructField" => SiteKind::Field,
            _ => return None,
        })
    }

    /// Whether every mutant here replaces the wrapped expression by one of its type, so it can
    /// be an arm of that expression where its function cannot hold whole-body arms.
    fn keeps_type(self) -> bool {
        matches!(self, SiteKind::Binary | SiteKind::Unary | SiteKind::Guard)
    }
}

pub struct SitePlan {
    /// Its function, in `Plan::fns`.
    pub func: usize,
    pub kind: SiteKind,
    /// Byte range of the expression the probe wraps.
    pub wrap: (usize, usize),
    /// Written before the probe: `name: ` for a shorthand field `name`.
    pub label: Option<String>,
    /// A `,` written after the probe: a match arm's block body that had none.
    pub comma: bool,
    pub mutants: Vec<usize>,
    /// Why its probe was set aside (it did not compile): its mutants fall back to the function.
    pub dropped: Option<String>,
}

pub struct SourceFile {
    /// From the tree's root.
    pub path: String,
    pub text: String,
}

#[derive(Default)]
pub struct Plan {
    pub files: Vec<SourceFile>,
    /// Indexed by `Fid`.
    pub fns: Vec<FnPlan>,
    /// Indexed by `Sid`.
    pub sites: Vec<SitePlan>,
    /// Per mutant: its file.
    pub file_of: Vec<usize>,
    /// Per mutant: the function whose body holds it, if any.
    pub owner: Vec<Option<usize>>,
    /// Per mutant: its site, if its expression was found where a probe may go.
    pub site_of: Vec<Option<usize>>,
    /// Per mutant: the byte range cargo-mutants replaces.
    pub at: Vec<(usize, usize)>,
    /// Per mutant: rustc's reason when its arm did not compile.
    pub rejected: Vec<Option<String>>,
}

/// How a mutant is tested.
pub enum Route {
    /// In the schema build, as `WEIR_SCHEMA_MUTANT=<mutant + 1>`; its function.
    Arm(Fid),
    /// In a build of its own.
    Standalone { why: String },
    /// Its arm did not compile.
    Unviable(String),
}

impl Plan {
    pub fn route(&self, m: usize) -> Route {
        if let Some(why) = &self.rejected[m] {
            return Route::Unviable(why.clone());
        }
        let Some(f) = self.owner[m] else {
            return Route::Standalone {
                why: "not inside a function body".into(),
            };
        };
        let fp = &self.fns[f];
        match fp.mode {
            Mode::Arms => Route::Arm(fid(f)),
            Mode::Probe if self.expression_arm(m) => Route::Arm(fid(f)),
            Mode::Probe | Mode::Bare => Route::Standalone {
                why: fp.why.clone().unwrap_or_default(),
            },
        }
    }

    /// What a test must evaluate before it can observe mutant `m`; `None` when the build records
    /// nothing of it (its function is `Bare`, or it is in none), so every test answers to it.
    pub fn reach(&self, m: usize) -> Option<Reach> {
        let f = self.owner[m]?;
        if self.fns[f].mode == Mode::Bare {
            return None;
        }
        Some(match self.site_of[m] {
            Some(s) if self.sites[s].dropped.is_none() => Reach::Site(sid(s)),
            _ => Reach::Fn(fid(f)),
        })
    }

    /// Whether mutant `m` is an arm of its own expression (in a `Probe` function).
    fn expression_arm(&self, m: usize) -> bool {
        self.site_of[m].is_some_and(|s| self.arms_at(s))
    }

    fn arms_at(&self, s: usize) -> bool {
        let sp = &self.sites[s];
        sp.dropped.is_none() && sp.kind.keeps_type() && self.fns[sp.func].mode == Mode::Probe
    }

    /// The runtime's index for `r`: functions first, then sites.
    pub fn bit(&self, r: Reach) -> usize {
        match r {
            Reach::Fn(f) => f as usize,
            Reach::Site(s) => self.fns.len() + s as usize,
        }
    }

    /// How many indices the runtime marks.
    pub fn bits(&self) -> usize {
        self.fns.len() + self.sites.len()
    }

    /// What index `bit` names wherever the plan numbers it, while the source is unchanged: the
    /// file and offsets of the function's body or the site's expression; `None` when the build
    /// records nothing there (a `Bare` function, a dropped site).
    pub fn identity(&self, bit: usize) -> Option<String> {
        if let Some(fp) = self.fns.get(bit) {
            return (fp.mode != Mode::Bare)
                .then(|| format!("fn {} {}", self.files[fp.file].path, fp.block.0));
        }
        let sp = &self.sites[bit - self.fns.len()];
        let fp = &self.fns[sp.func];
        (sp.dropped.is_none() && fp.mode != Mode::Bare).then(|| {
            format!(
                "site {} {} {} {:?}",
                self.files[fp.file].path, sp.wrap.0, sp.wrap.1, sp.kind
            )
        })
    }

    /// Demotes function `f` one step (`Arms` → `Probe` → `Bare`) for `why`; `false` if it was
    /// already `Bare`.
    pub fn demote(&mut self, f: usize, why: String) -> bool {
        let fp = &mut self.fns[f];
        fp.mode = match fp.mode {
            Mode::Arms => Mode::Probe,
            Mode::Probe => Mode::Bare,
            Mode::Bare => return false,
        };
        fp.why = Some(why);
        true
    }

    /// rustc rejects code the rewrite added: the arm of a mutant that does not compile (unviable,
    /// as it would be alone), else a site's probe, which is dropped, else the rewrite of a
    /// function, which is demoted. Error codes for items defined twice point at the rewrite, never
    /// the mutant. Arms whose function is demoted or whose site is dropped in this round have
    /// their errors set aside: they may be the rewrite's, and the next build tells. Returns how
    /// many arms, sites and functions changed.
    pub fn blame(
        &mut self,
        generated: &[Generated],
        errors: &[CompileError],
    ) -> Result<usize, String> {
        const DUPLICATED: &[&str] = &["E0119", "E0201", "E0428", "E0592"];
        let mut demote: BTreeMap<usize, &str> = BTreeMap::new();
        let mut drop: BTreeMap<usize, &str> = BTreeMap::new();
        let mut reject: Vec<(usize, &str)> = Vec::new();
        for e in errors {
            if e.at.is_empty() && e.message.starts_with("aborting due to") {
                continue;
            }
            let owner = (e.at.iter()).find_map(|(path, line)| {
                let g = generated.iter().find(|g| &g.path == path)?;
                owner_at(g, *line)
            });
            let duplicated = e.code.as_deref().is_some_and(|c| DUPLICATED.contains(&c));
            match owner {
                Some(Owner::Arm(m)) if !duplicated => reject.push((m, &e.message)),
                Some(Owner::Arm(m)) => {
                    let f = self.owner[m].expect("an arm's mutant has a function");
                    demote.entry(f).or_insert(&e.message);
                }
                Some(Owner::Site(s)) => {
                    drop.entry(s).or_insert(&e.message);
                }
                Some(Owner::Fn(f)) => {
                    demote.entry(f).or_insert(&e.message);
                }
                None => {
                    return Err(format!(
                        "the schema build fails outside any rewrite:\n{}",
                        e.rendered
                    ));
                }
            }
        }
        let mut changed = 0;
        for (&f, why) in &demote {
            if self.demote(f, format!("its rewrite does not compile: {why}")) {
                changed += 1;
            }
        }
        for (&s, why) in &drop {
            let sp = &mut self.sites[s];
            if !demote.contains_key(&sp.func) && sp.dropped.is_none() {
                sp.dropped = Some(format!("its probe does not compile: {why}"));
                changed += 1;
            }
        }
        for (m, why) in reject {
            let f = self.owner[m].expect("an arm's mutant has a function");
            let site_dropped = self.site_of[m].is_some_and(|s| drop.contains_key(&s));
            if !demote.contains_key(&f) && !site_dropped && self.rejected[m].is_none() {
                self.rejected[m] = Some(why.to_string());
                changed += 1;
            }
        }
        if changed == 0 {
            let all: Vec<&str> = errors.iter().map(|e| e.rendered.as_str()).collect();
            return Err(format!(
                "the schema build fails and no rewrite is to blame:\n{}",
                all.join("\n")
            ));
        }
        Ok(changed)
    }

    /// The key of what the plan was made from: each mutant (its name, file and replacement) in
    /// order and the text of each mutated file. Two plans of one key are the same plan.
    pub fn key(&self, mutants: &[Mutant]) -> u128 {
        let mut h = Hasher::new();
        for m in mutants {
            h.str(&m.name).str(&m.file).str(&m.replacement);
        }
        for f in &self.files {
            h.str(&f.path).str(&f.text);
        }
        h.finish()
    }

    /// What its builds set aside, under the plan's `key`.
    pub fn set_aside(&self, key: u128) -> SetAside {
        SetAside {
            key,
            fns: (self.fns.iter().enumerate())
                .filter(|(_, fp)| fp.mode != Mode::Arms)
                .map(|(f, fp)| (f, fp.mode, fp.why.clone().unwrap_or_default()))
                .collect(),
            sites: (self.sites.iter().enumerate())
                .filter_map(|(s, sp)| Some((s, sp.dropped.clone()?)))
                .collect(),
            arms: (self.rejected.iter().enumerate())
                .filter_map(|(m, why)| Some((m, why.clone()?)))
                .collect(),
        }
    }

    /// Starts from what an earlier build of this same plan (`set_aside.key == self.key(…)`)
    /// set aside, so its first build writes what that one built.
    pub fn restore(&mut self, set_aside: &SetAside) {
        for (f, mode, why) in &set_aside.fns {
            if let Some(fp) = self.fns.get_mut(*f) {
                fp.mode = *mode;
                fp.why = Some(why.clone());
            }
        }
        for (s, why) in &set_aside.sites {
            if let Some(sp) = self.sites.get_mut(*s) {
                sp.dropped = Some(why.clone());
            }
        }
        for (m, why) in &set_aside.arms {
            if let Some(r) = self.rejected.get_mut(*m) {
                *r = Some(why.clone());
            }
        }
    }

    /// The runtime module the rewrite calls.
    pub fn runtime(&self) -> String {
        include_str!("runtime.rs.in")
            .replace("{FNS}", &self.fns.len().to_string())
            .replace("{BITS}", &self.bits().max(1).to_string())
    }
}

/// What a plan's builds set aside (`Plan::blame`), kept with the build (`prove::Kept`) so the
/// next pass over the same plan writes, at once, what was built: functions not `Arms`, dropped
/// probes and rejected arms, each with why, by index.
#[derive(Debug, PartialEq, Default)]
pub struct SetAside {
    pub key: u128,
    pub fns: Vec<(usize, Mode, String)>,
    pub sites: Vec<(usize, String)>,
    pub arms: Vec<(usize, String)>,
}

impl Mode {
    pub fn name(self) -> &'static str {
        match self {
            Mode::Arms => "arms",
            Mode::Probe => "probe",
            Mode::Bare => "bare",
        }
    }

    pub fn named(s: &str) -> Option<Mode> {
        [Mode::Arms, Mode::Probe, Mode::Bare]
            .into_iter()
            .find(|m| m.name() == s)
    }
}

pub fn fid(f: usize) -> Fid {
    Fid::try_from(f).expect("fewer than 2^32 functions")
}

pub fn sid(s: usize) -> Sid {
    Sid::try_from(s).expect("fewer than 2^32 sites")
}

/// The id a mutant runs under: its index plus one, so 0 is the unmutated program.
pub fn mutant_id(m: usize) -> u32 {
    u32::try_from(m + 1).expect("fewer than 2^32 mutants")
}

/// Reads and parses every file with a mutant under `root`, places each mutant in the innermost
/// function body that holds it, and finds the expression each changes.
pub fn plan(root: &Path, mutants: &[Mutant]) -> Result<Plan, String> {
    let mut by_path: BTreeMap<&str, usize> = BTreeMap::new();
    let mut files = Vec::new();
    let mut file_of = Vec::with_capacity(mutants.len());
    for m in mutants {
        let i = *by_path.entry(m.file.as_str()).or_insert_with(|| {
            files.push(m.file.clone());
            files.len() - 1
        });
        file_of.push(i);
    }
    let mut plan = Plan {
        files: Vec::new(),
        fns: Vec::new(),
        sites: Vec::new(),
        file_of,
        owner: vec![None; mutants.len()],
        site_of: vec![None; mutants.len()],
        at: vec![(0, 0); mutants.len()],
        rejected: vec![None; mutants.len()],
    };
    for (fi, path) in files.into_iter().enumerate() {
        let text = std::fs::read_to_string(root.join(&path)).map_err(|e| format!("{path}: {e}"))?;
        plan_file(&mut plan, mutants, fi, &path, &text)?;
        plan.files.push(SourceFile { path, text });
    }
    Ok(plan)
}

/// Plans the mutants of file `fi` (`path`, `text`).
fn plan_file(
    plan: &mut Plan,
    mutants: &[Mutant],
    fi: usize,
    path: &str,
    text: &str,
) -> Result<(), String> {
    let ast = syn::parse_file(text).map_err(|e| format!("{path}: {e}"))?;
    let lines = Lines::new(text);
    let mut v = Sites {
        lines: &lines,
        sites: Vec::new(),
        stack: Vec::new(),
        candidates: BTreeMap::new(),
        opaque: 0,
    };
    v.visit_file(&ast);
    let Sites {
        sites, candidates, ..
    } = v;
    let in_lib = path.starts_with("src/") && path != "src/main.rs" && !path.starts_with("src/bin/");
    // Site index → its FnPlan, made on its first mutant; candidate → its SitePlan.
    let mut planned: BTreeMap<usize, usize> = BTreeMap::new();
    let mut probed: BTreeMap<(SiteKind, usize), usize> = BTreeMap::new();
    for m in (0..mutants.len()).filter(|&m| plan.file_of[m] == fi) {
        let mu = &mutants[m];
        let (Some(s), Some(e)) = (lines.byte(mu.span.start), lines.byte(mu.span.end)) else {
            return Err(format!(
                "{}: span outside {path}; is the diff out of date?",
                mu.name
            ));
        };
        check_text(mu, &text[s..e])?;
        plan.at[m] = (s, e);
        let inner = (sites.iter().enumerate())
            .filter(|(_, st)| st.block.0 < s && e < st.block.1)
            .min_by_key(|(_, st)| st.block.1 - st.block.0)
            .map(|(i, _)| i);
        let Some(si) = inner else { continue };
        let f = *planned.entry(si).or_insert_with(|| {
            let st = &sites[si];
            let (mode, why) = match &st.bare {
                _ if !in_lib => (Mode::Bare, Some("outside the library crate".into())),
                Some(why) => (Mode::Bare, Some(why.clone())),
                None => match &st.probe_only {
                    Some(why) => (Mode::Probe, Some(why.clone())),
                    None => (Mode::Arms, None),
                },
            };
            plan.fns.push(FnPlan {
                file: fi,
                block: st.block,
                mode,
                why,
                mutants: Vec::new(),
            });
            plan.fns.len() - 1
        });
        plan.fns[f].mutants.push(m);
        plan.owner[m] = Some(f);
        let Some(kind) = SiteKind::of(&mu.genre) else {
            continue;
        };
        let key = match kind {
            SiteKind::Binary | SiteKind::Unary | SiteKind::Guard => Key::Span(s, e),
            SiteKind::Arm | SiteKind::Field => Key::Start(s),
        };
        let Some(c) = candidates.get(&(kind, key)) else {
            continue;
        };
        let at = *probed.entry((kind, c.wrap.0)).or_insert_with(|| {
            plan.sites.push(SitePlan {
                func: f,
                kind,
                wrap: c.wrap,
                label: c.label.clone(),
                comma: c.comma,
                mutants: Vec::new(),
                dropped: None,
            });
            plan.sites.len() - 1
        });
        plan.sites[at].mutants.push(m);
        plan.site_of[m] = Some(at);
    }
    // A mutated function inside another is copied into each of the outer one's arms, so it is
    // left as written.
    for (&si, &f) in &planned {
        let mut up = sites[si].parent;
        while let Some(p) = up {
            if planned.contains_key(&p) {
                plan.fns[f].mode = Mode::Bare;
                plan.fns[f].why = Some("inside another mutated function".into());
                break;
            }
            up = sites[p].parent;
        }
    }
    Ok(())
}

/// An operator mutant names the text it replaces; a mismatch means the tree changed between its
/// listing and this read.
fn check_text(m: &Mutant, text: &str) -> Result<(), String> {
    let named = match m.genre.as_str() {
        "BinaryOperator" => m
            .name
            .split(": replace ")
            .nth(1)
            .and_then(|r| r.split(" with ").next()),
        "UnaryOperator" => m
            .name
            .split(": delete ")
            .nth(1)
            .and_then(|r| r.split(" in ").next()),
        _ => None,
    };
    match named {
        Some(op) if op != text => Err(format!(
            "{}: the source has `{text}` there; did the tree change under the pass?",
            m.name
        )),
        _ => Ok(()),
    }
}

/// A file rewritten for the schema build, and which of its lines belong to which arm, site or
/// function, so a compiler error can be traced to what caused it.
pub struct Generated {
    pub path: String,
    pub text: String,
    pub regions: Vec<Region>,
}

pub struct Region {
    /// First and last line, from 1.
    pub lines: (usize, usize),
    pub owner: Owner,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Owner {
    Arm(usize),
    Site(usize),
    Fn(usize),
}

/// Every file with a function not `Bare`, rewritten.
pub fn generate(plan: &Plan, mutants: &[Mutant]) -> Vec<Generated> {
    let mut out = Vec::new();
    for (fi, file) in plan.files.iter().enumerate() {
        let mut fns: Vec<usize> = (0..plan.fns.len())
            .filter(|&f| plan.fns[f].file == fi && plan.fns[f].mode != Mode::Bare)
            .collect();
        if fns.is_empty() {
            continue;
        }
        fns.sort_by_key(|&f| plan.fns[f].block.0);
        let text = &file.text;
        let mut g = Gen {
            plan,
            mutants,
            text,
            w: Writer {
                text: String::with_capacity(text.len() * 2),
                line: 1,
            },
            regions: Vec::new(),
        };
        let mut cursor = 0;
        for f in fns {
            let fp = &plan.fns[f];
            let (b0, b1) = fp.block;
            let body = &text[b0..b1];
            g.w.push(&text[cursor..b0]);
            let first = g.w.line;
            let arms: Vec<usize> = (fp.mutants.iter().copied())
                .filter(|&m| plan.rejected[m].is_none())
                .collect();
            let mut sites: Vec<usize> = (0..plan.sites.len())
                .filter(|&s| plan.sites[s].func == f && plan.sites[s].dropped.is_none())
                .collect();
            sites.sort_by_key(|&s| (plan.sites[s].wrap.0, usize::MAX - plan.sites[s].wrap.1, s));
            let enter = format!("crate::{RUNTIME_MODULE}::enter({})", fid(f));
            if fp.mode == Mode::Arms && !arms.is_empty() {
                g.w.push(&format!("{{\nmatch {enter} {{\n"));
                for m in arms {
                    let start = g.w.line;
                    let (s, e) = plan.at[m];
                    g.w.push(&format!("{} => ", mutant_id(m)));
                    g.w.push(&body[..s - b0]);
                    g.w.push(&mutants[m].replacement);
                    g.w.push(&body[e - b0..]);
                    g.w.push(",\n");
                    g.regions.push(Region {
                        lines: (start, g.w.line - 1),
                        owner: Owner::Arm(m),
                    });
                }
                g.w.push("_ => ");
                g.emit((b0, b1), &sites);
                g.w.push(",\n}\n}");
            } else {
                g.w.push(&format!("{{\nlet _ = {enter};\n"));
                g.emit((b0, b1), &sites);
                g.w.push("\n}");
            }
            g.regions.push(Region {
                lines: (first, g.w.line),
                owner: Owner::Fn(f),
            });
            cursor = b1;
        }
        g.w.push(&text[cursor..]);
        out.push(Generated {
            path: file.path.clone(),
            text: g.w.text,
            regions: g.regions,
        });
    }
    out
}

/// One file's rewrite in progress.
struct Gen<'a> {
    plan: &'a Plan,
    mutants: &'a [Mutant],
    text: &'a str,
    w: Writer,
    regions: Vec<Region>,
}

impl Gen<'_> {
    /// Writes `text[a..b]` with each of `sites` (inside it, ordered by start, outer first)
    /// probed: `at(hit(sid), expr)`, or in a `Probe` function whose site holds mutants of the
    /// expression's type, `(match site(sid) { id => mutated, …, _ => expr })`.
    fn emit(&mut self, (a, b): (usize, usize), sites: &[usize]) {
        let rt = format!("crate::{RUNTIME_MODULE}");
        let mut cursor = a;
        let mut i = 0;
        while i < sites.len() {
            let s = sites[i];
            let sp = &self.plan.sites[s];
            let (s0, s1) = sp.wrap;
            let mut j = i + 1;
            while j < sites.len() && {
                let w = self.plan.sites[sites[j]].wrap;
                w.0 < s1 || w == sp.wrap
            } {
                j += 1;
            }
            self.w.push(&self.text[cursor..s0]);
            let first = self.w.line;
            let arms: Vec<usize> = if self.plan.arms_at(s) {
                (sp.mutants.iter().copied())
                    .filter(|&m| self.plan.rejected[m].is_none())
                    .collect()
            } else {
                Vec::new()
            };
            if arms.is_empty() {
                let label = sp.label.as_deref().unwrap_or("");
                self.w.push(&format!("{label}{rt}::at({rt}::hit({s}),\n"));
                self.emit((s0, s1), &sites[i + 1..j]);
                self.w.push("\n)");
            } else {
                self.w.push(&format!("(match {rt}::site({s}) {{\n"));
                for m in arms {
                    let start = self.w.line;
                    let (ms, me) = self.plan.at[m];
                    self.w.push(&format!("{} => (", mutant_id(m)));
                    self.w.push(&self.text[s0..ms]);
                    self.w.push(&self.mutants[m].replacement);
                    self.w.push(&self.text[me..s1]);
                    self.w.push("),\n");
                    self.regions.push(Region {
                        lines: (start, self.w.line - 1),
                        owner: Owner::Arm(m),
                    });
                }
                self.w.push("_ => (");
                self.emit((s0, s1), &sites[i + 1..j]);
                self.w.push("),\n})");
            }
            if sp.comma {
                self.w.push(",");
            }
            self.regions.push(Region {
                lines: (first, self.w.line),
                owner: Owner::Site(s),
            });
            cursor = s1;
            i = j;
        }
        self.w.push(&self.text[cursor..b]);
    }
}

/// The innermost arm, site or function of `g` holding `line`.
pub fn owner_at(g: &Generated, line: usize) -> Option<Owner> {
    let rank = |o: Owner| match o {
        Owner::Arm(_) => 0,
        Owner::Site(_) => 1,
        Owner::Fn(_) => 2,
    };
    (g.regions.iter())
        .filter(|r| r.lines.0 <= line && line <= r.lines.1)
        .min_by_key(|r| (r.lines.1 - r.lines.0, rank(r.owner)))
        .map(|r| r.owner)
}

struct Writer {
    text: String,
    line: usize,
}

impl Writer {
    fn push(&mut self, s: &str) {
        self.text.push_str(s);
        self.line += s.bytes().filter(|&b| b == b'\n').count();
    }
}

/// Line starts of a file, to turn proc-macro2's (line, char column) into byte offsets.
pub struct Lines<'t> {
    text: &'t str,
    starts: Vec<usize>,
}

impl<'t> Lines<'t> {
    pub fn new(text: &'t str) -> Lines<'t> {
        let starts = std::iter::once(0)
            .chain(text.match_indices('\n').map(|(i, _)| i + 1))
            .collect();
        Lines { text, starts }
    }

    pub fn byte(&self, p: Pos) -> Option<usize> {
        let s = *self.starts.get(p.line.checked_sub(1)?)?;
        let rest = &self.text[s..];
        match rest.char_indices().nth(p.col) {
            Some((b, _)) => Some(s + b),
            None if rest.chars().count() == p.col => Some(self.text.len()),
            None => None,
        }
    }

    fn range(&self, span: proc_macro2::Span) -> Option<(usize, usize)> {
        let pos = |lc: proc_macro2::LineColumn| Pos {
            line: lc.line,
            col: lc.column,
        };
        Some((self.byte(pos(span.start()))?, self.byte(pos(span.end()))?))
    }
}

/// A function body in a file, and what rules out rewriting it.
struct Site {
    block: (usize, usize),
    parent: Option<usize>,
    /// Why no probe may be added.
    bare: Option<String>,
    /// Why it may only be probed.
    probe_only: Option<String>,
}

/// How a mutant's span names the expression it changes: an operator or guard by its exact
/// span, an arm or a field by where it starts.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Key {
    Span(usize, usize),
    Start(usize),
}

/// An expression a probe may wrap.
struct Candidate {
    wrap: (usize, usize),
    label: Option<String>,
    comma: bool,
}

struct Sites<'a, 't> {
    lines: &'a Lines<'t>,
    sites: Vec<Site>,
    stack: Vec<usize>,
    candidates: BTreeMap<(SiteKind, Key), Candidate>,
    /// Depth inside code no call may be added to: constant contexts and patterns.
    opaque: usize,
}

impl Sites<'_, '_> {
    fn enter(&mut self, attrs: &[syn::Attribute], sig: &syn::Signature, block: &syn::Block) {
        let open = self.lines.range(block.brace_token.span.open());
        let close = self.lines.range(block.brace_token.span.close());
        let block = open
            .zip(close)
            .map(|(o, c)| (o.0, c.1))
            .expect("syn's spans lie in the file");
        let bare = if sig.constness.is_some() {
            Some("const fn: a probe is not const".into())
        } else if attrs
            .iter()
            .any(|a| matches!(a.style, syn::AttrStyle::Inner(_)))
        {
            Some("inner attributes on its body".into())
        } else {
            None
        };
        let probe_only = returns_impl(&sig.output)
            .then(|| "returns `impl Trait`: its arms would be distinct opaque types".into());
        self.sites.push(Site {
            block,
            parent: self.stack.last().copied(),
            bare,
            probe_only,
        });
        self.stack.push(self.sites.len() - 1);
    }

    fn opaque(&mut self, visit: impl FnOnce(&mut Self)) {
        self.opaque += 1;
        visit(self);
        self.opaque -= 1;
    }

    fn candidate(
        &mut self,
        kind: SiteKind,
        key: Option<Key>,
        wrap: impl Spanned,
        label: Option<String>,
        comma: bool,
    ) {
        if self.opaque > 0 {
            return;
        }
        let (Some(key), Some(wrap)) = (key, self.lines.range(wrap.span())) else {
            return;
        };
        self.candidates
            .insert((kind, key), Candidate { wrap, label, comma });
    }

    /// Where an item with `attrs` before `rest` starts, and where `rest` does.
    fn starts(&self, attrs: &[syn::Attribute], rest: proc_macro2::Span) -> Vec<usize> {
        (attrs.first().map(|a| a.span()).into_iter())
            .chain([rest])
            .filter_map(|s| Some(self.lines.range(s)?.0))
            .collect()
    }
}

impl<'ast> Visit<'ast> for Sites<'_, '_> {
    fn visit_item_fn(&mut self, f: &'ast syn::ItemFn) {
        self.enter(&f.attrs, &f.sig, &f.block);
        syn::visit::visit_item_fn(self, f);
        self.stack.pop();
    }

    fn visit_impl_item_fn(&mut self, f: &'ast syn::ImplItemFn) {
        self.enter(&f.attrs, &f.sig, &f.block);
        syn::visit::visit_impl_item_fn(self, f);
        self.stack.pop();
    }

    fn visit_trait_item_fn(&mut self, f: &'ast syn::TraitItemFn) {
        let Some(block) = &f.default else {
            return syn::visit::visit_trait_item_fn(self, f);
        };
        self.enter(&f.attrs, &f.sig, block);
        syn::visit::visit_trait_item_fn(self, f);
        self.stack.pop();
    }

    fn visit_item_const(&mut self, i: &'ast syn::ItemConst) {
        self.opaque(|v| syn::visit::visit_item_const(v, i));
    }

    fn visit_item_static(&mut self, i: &'ast syn::ItemStatic) {
        self.opaque(|v| syn::visit::visit_item_static(v, i));
    }

    fn visit_impl_item_const(&mut self, i: &'ast syn::ImplItemConst) {
        self.opaque(|v| syn::visit::visit_impl_item_const(v, i));
    }

    fn visit_trait_item_const(&mut self, i: &'ast syn::TraitItemConst) {
        self.opaque(|v| syn::visit::visit_trait_item_const(v, i));
    }

    fn visit_expr_const(&mut self, e: &'ast syn::ExprConst) {
        self.opaque(|v| syn::visit::visit_expr_const(v, e));
    }

    fn visit_type_array(&mut self, t: &'ast syn::TypeArray) {
        self.opaque(|v| syn::visit::visit_type_array(v, t));
    }

    fn visit_expr_repeat(&mut self, e: &'ast syn::ExprRepeat) {
        self.visit_expr(&e.expr);
        self.opaque(|v| v.visit_expr(&e.len));
    }

    fn visit_generic_argument(&mut self, a: &'ast syn::GenericArgument) {
        match a {
            syn::GenericArgument::Const(_) | syn::GenericArgument::AssocConst(_) => {
                self.opaque(|v| syn::visit::visit_generic_argument(v, a));
            }
            _ => syn::visit::visit_generic_argument(self, a),
        }
    }

    fn visit_const_param(&mut self, p: &'ast syn::ConstParam) {
        self.opaque(|v| syn::visit::visit_const_param(v, p));
    }

    fn visit_variant(&mut self, x: &'ast syn::Variant) {
        self.opaque(|v| syn::visit::visit_variant(v, x));
    }

    fn visit_pat(&mut self, p: &'ast syn::Pat) {
        self.opaque(|v| syn::visit::visit_pat(v, p));
    }

    fn visit_expr_binary(&mut self, e: &'ast syn::ExprBinary) {
        let key = self.lines.range(e.op.span()).map(|(s, t)| Key::Span(s, t));
        self.candidate(SiteKind::Binary, key, e, None, false);
        syn::visit::visit_expr_binary(self, e);
    }

    fn visit_expr_unary(&mut self, e: &'ast syn::ExprUnary) {
        if matches!(e.op, syn::UnOp::Not(_) | syn::UnOp::Neg(_)) {
            let key = self.lines.range(e.op.span()).map(|(s, t)| Key::Span(s, t));
            self.candidate(SiteKind::Unary, key, e, None, false);
        }
        syn::visit::visit_expr_unary(self, e);
    }

    fn visit_arm(&mut self, a: &'ast syn::Arm) {
        if let Some((_, guard)) = &a.guard {
            let key = self.lines.range(guard.span()).map(|(s, t)| Key::Span(s, t));
            self.candidate(SiteKind::Guard, key, guard, None, false);
        }
        for start in self.starts(&a.attrs, a.pat.span()) {
            self.candidate(
                SiteKind::Arm,
                Some(Key::Start(start)),
                &a.body,
                None,
                a.comma.is_none(),
            );
        }
        syn::visit::visit_arm(self, a);
    }

    fn visit_field_value(&mut self, f: &'ast syn::FieldValue) {
        let label = match (&f.member, &f.colon_token) {
            (syn::Member::Named(name), None) => Some(format!("{name}: ")),
            _ => None,
        };
        for start in self.starts(&f.attrs, f.member.span()) {
            self.candidate(
                SiteKind::Field,
                Some(Key::Start(start)),
                &f.expr,
                label.clone(),
                false,
            );
        }
        syn::visit::visit_field_value(self, f);
    }
}

fn returns_impl(out: &syn::ReturnType) -> bool {
    struct Finds(bool);
    impl<'ast> Visit<'ast> for Finds {
        fn visit_type_impl_trait(&mut self, _: &'ast syn::TypeImplTrait) {
            self.0 = true;
        }
    }
    let mut v = Finds(false);
    v.visit_return_type(out);
    v.0
}

#[cfg(test)]
mod tests {
    use super::*;

    const SRC: &str = r#"fn f(n: usize) -> [u8; 4] {
    const K: usize = 1 + 1;
    assert!(n == 1);
    let a = [0u8; 2 + 2];
    let m = n * 2;
    match m {
        1..=3 if !(n > 0) => a,
        _ => [K as u8; 4],
    }
}

fn g(n: u32) -> impl Fn(u32) -> bool {
    move |x| x + 1 == n && -(x as i32) < 0
}
"#;

    /// `what` of the `nth` `text` of `SRC`, `len` bytes of it replaced by `with`.
    fn at(genre: &str, what: &str, text: &str, nth: usize, len: usize, with: &str) -> Mutant {
        let b = SRC.match_indices(text).nth(nth).unwrap().0;
        let pos = |b: usize| Pos {
            line: SRC[..b].matches('\n').count() + 1,
            col: SRC[..b].rsplit('\n').next().unwrap().chars().count(),
        };
        let mut m = crate::list::tests::mutant(what, "", 1);
        m.name = format!("src/a.rs:1:1: {what}");
        m.span = crate::list::Span {
            start: pos(b),
            end: pos(b + len),
        };
        m.replacement = with.into();
        m.genre = genre.into();
        m
    }

    #[test]
    fn constant_contexts_macros_and_patterns_fall_back_to_the_function() {
        let root = std::env::temp_dir().join(format!("weir-mutants-schema-{}", std::process::id()));
        std::fs::create_dir_all(root.join("src")).unwrap();
        std::fs::write(root.join("src/a.rs"), SRC).unwrap();
        let mutants = [
            at("BinaryOperator", "replace + with - in f", "+ 1;", 0, 1, "-"),
            at(
                "BinaryOperator",
                "replace == with != in f",
                "==",
                0,
                2,
                "!=",
            ),
            at("BinaryOperator", "replace + with - in f", "+ 2", 0, 1, "-"),
            at("BinaryOperator", "replace * with + in f", "*", 0, 1, "+"),
            at(
                "MatchArmGuard",
                "replace match guard !(n > 0) with true in f",
                "!(n > 0)",
                0,
                8,
                "true",
            ),
            at("UnaryOperator", "delete ! in f", "!(n >", 0, 1, ""),
            at(
                "BinaryOperator",
                "replace == with != in g",
                "==",
                1,
                2,
                "!=",
            ),
            at("UnaryOperator", "delete - in g", "-(x", 0, 1, ""),
            at(
                "FnValue",
                "replace g -> impl Fn(u32) -> bool with Default::default()",
                "move",
                0,
                4,
                "Default::default()",
            ),
        ];
        let plan = super::plan(&root, &mutants).unwrap();
        let mut restored = super::plan(&root, &mutants).unwrap();
        let mut demoted = super::plan(&root, &mutants).unwrap();
        std::fs::remove_dir_all(&root).unwrap();
        // What builds set aside comes back on a plan of the same key, and generates the same.
        let key = plan.key(&mutants);
        assert_eq!(demoted.key(&mutants), key);
        assert_ne!(plan.key(&mutants[1..]), key);
        demoted.demote(demoted.owner[6].unwrap(), "rewrite".into());
        demoted.rejected[3] = Some("E0308".into());
        let s4 = demoted.site_of[4].unwrap();
        demoted.sites[s4].dropped = Some("probe".into());
        let kept = demoted.set_aside(key);
        restored.restore(&kept);
        assert_eq!(restored.set_aside(key), kept);
        let text = |p: &Plan| -> Vec<String> {
            generate(p, &mutants).into_iter().map(|g| g.text).collect()
        };
        assert_eq!(text(&restored), text(&demoted));
        let f = Reach::Fn(fid(plan.owner[0].unwrap()));
        let reach: Vec<Option<Reach>> = (0..mutants.len()).map(|m| plan.reach(m)).collect();
        for (m, why) in [
            (0, "a const item"),
            (1, "a macro's tokens"),
            (2, "an array length"),
        ] {
            assert_eq!(reach[m], Some(f), "{why}");
        }
        for m in [3, 4, 5, 6, 7] {
            assert!(
                matches!(reach[m], Some(Reach::Site(_))),
                "{}",
                mutants[m].name
            );
        }
        assert!(
            matches!(plan.route(6), Route::Arm(_)),
            "an operator of an impl-Trait function"
        );
        assert!(matches!(plan.route(7), Route::Arm(_)));
        assert!(
            matches!(plan.route(8), Route::Standalone { .. }),
            "its whole body"
        );
        assert!(matches!(reach[8], Some(Reach::Fn(_))));
        let g = &generate(&plan, &mutants)[0];
        syn::parse_file(&g.text).unwrap_or_else(|e| panic!("{e}\n{}", g.text));
        assert!(
            g.text.contains("(match crate::__weir_mutants::site("),
            "{}",
            g.text
        );
        let arm = g.text.find(&format!("{} => (x + 1 != n)", mutant_id(6)));
        assert!(arm.is_some(), "{}", g.text);
        // Every arm's lines lie in its site's, and each site's in its function's.
        let arm_line = g.text[..arm.unwrap()].matches('\n').count() + 1;
        assert_eq!(owner_at(g, arm_line), Some(Owner::Arm(6)));
    }
}
