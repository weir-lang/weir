//! Native backend for the Core W slice: Core W → MIR → step frames → LLVM IR → clang.

mod apple;
pub mod budget;
mod cgu;
pub mod confine;
pub mod cost;
pub mod header;
pub mod library;
pub mod llvm;
pub mod lower;
pub mod manifest;
pub mod mir;
pub mod passes;
pub mod visit;

use std::borrow::Cow;
use std::fmt::Write as _;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::Path;
use std::process::{Command, Output};
use std::sync::Mutex;

use crate::cache::{self, Scratch, io_err};
use crate::check::Index;
use crate::prelude::Feature as CpuFeature;
use crate::syntax::{FileId, Render, SourceMap, Span, rename};

/// Why a program is outside the native slice: what, where when known, and the units of code
/// whose lowering met it (`within`).
#[derive(Debug, Clone)]
pub struct Outside {
    pub what: String,
    pub span: Option<Span>,
    /// The function, clause and glue instances being lowered when it was met, innermost
    /// first, each with where it is declared or run: the instantiation chain down from `main`.
    pub within: Vec<(String, Span)>,
}

impl Outside {
    pub fn at(what: impl Into<String>, span: Span) -> Self {
        Outside {
            what: what.into(),
            span: Some(span),
            within: Vec::new(),
        }
    }

    /// It, met while lowering `unit` (declared or run at `span`).
    pub fn within(mut self, unit: String, span: Span) -> Self {
        self.within.push((unit, span));
        self
    }
}

impl From<String> for Outside {
    fn from(what: String) -> Self {
        Outside {
            what,
            span: None,
            within: Vec::new(),
        }
    }
}

/// `text` as the author reads it at `span` (`syntax::rename`), then where `span` is: the
/// prelude, or `file:line:col`.
fn render_at(
    sm: &SourceMap,
    text: &str,
    span: Span,
    f: &mut std::fmt::Formatter<'_>,
) -> std::fmt::Result {
    match span.file {
        FileId::Prelude => write!(f, "{text} in the prelude"),
        FileId::User(_) => write!(f, "{} at {}", rename(sm, span, text), sm.at(span)),
    }
}

/// How many units of a refusal's chain its message names innermost first, before the
/// outermost: a recursion's chain (`INSTANCE_DEPTH`) runs to hundreds.
const WITHIN_SHOWN: usize = 8;

impl Render for Outside {
    fn render(&self, sm: &SourceMap, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.span {
            None => write!(f, "{}", self.what)?,
            Some(span) => render_at(sm, &self.what, span, f)?,
        }
        let n = self.within.len();
        for (i, (unit, span)) in self.within.iter().enumerate() {
            if i == WITHIN_SHOWN && n > WITHIN_SHOWN + 1 {
                write!(f, ", in {} more", n - WITHIN_SHOWN - 1)?;
            }
            if i < WITHIN_SHOWN || i + 1 == n {
                f.write_str(", in ")?;
                render_at(sm, unit, *span, f)?;
            }
        }
        Ok(())
    }
}

/// The cache key and lowering must observe the same entailed-check policy.
static KEEP_ELIDED: std::sync::LazyLock<bool> =
    std::sync::LazyLock::new(|| std::env::var_os("WEIR_KEEP_ELIDED").is_some_and(|v| v == "1"));

pub const RT_C: &str = include_str!("rt.c");
/// The real I/O backend (decision 390), built and linked with every program's runtime.
pub const RT_DEV_C: &str = include_str!("rt_dev.c");
pub const RT_DEV_H: &str = include_str!("rt_dev.h");

#[derive(Debug)]
pub enum BuildError {
    OutsideSlice(Outside),
    /// No compiler `weir build` can run: none found, or one [`Clang::usable`] refuses.
    ClangMissing(String),
    /// clang ran and failed, or the host is not one `weir build` targets.
    CompileFailed(String),
    /// A scratch or cache file could not be made, read or trusted; the message names the path.
    Io(String),
}

/// A scratch or cache failure (`crate::cache`), as a build reports it.
impl From<cache::Error> for BuildError {
    fn from(e: cache::Error) -> BuildError {
        BuildError::Io(e.0)
    }
}

/// The level clang compiles the program and the runtime at, named as clang names it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OptLevel {
    O0,
    O1,
    O2,
    O3,
    Os,
    Oz,
}

impl OptLevel {
    pub const ALL: [OptLevel; 6] = [
        OptLevel::O0,
        OptLevel::O1,
        OptLevel::O2,
        OptLevel::O3,
        OptLevel::Os,
        OptLevel::Oz,
    ];

    /// What `weir build -O` compiles at: `-O3` measured and not taken (decision 15568).
    pub const OPTIMISED: OptLevel = OptLevel::O2;

    /// clang's option for the level, which `weir build` takes under the same name.
    pub fn flag(self) -> &'static str {
        match self {
            OptLevel::O0 => "-O0",
            OptLevel::O1 => "-O1",
            OptLevel::O2 => "-O2",
            OptLevel::O3 => "-O3",
            OptLevel::Os => "-Os",
            OptLevel::Oz => "-Oz",
        }
    }

    /// The level `weir build`'s option `flag` names: clang's six, and `-O` for
    /// [`OptLevel::OPTIMISED`].
    pub fn from_flag(flag: &str) -> Option<OptLevel> {
        if flag == "-O" {
            return Some(OptLevel::OPTIMISED);
        }
        OptLevel::ALL.into_iter().find(|l| l.flag() == flag)
    }

    /// Whether LLVM's inliner and simplifications run: every level but `-O0`.
    pub fn optimising(self) -> bool {
        match self {
            OptLevel::O0 => false,
            OptLevel::O1 | OptLevel::O2 | OptLevel::O3 | OptLevel::Os | OptLevel::Oz => true,
        }
    }
}

/// What a build does with what the checker proved of a function's values (`Index::fn_claims`)
/// and with what every `Bool` holds (design decision 94).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ClaimMode {
    /// States ranges to LLVM: a `range` attribute, a `!range` load. Relations are not stated:
    /// assumed, they changed no measured row and cost build time (decision 12066).
    #[default]
    Stated,
    /// The ranges, and each relation between two values as an `llvm.assume`
    /// (`--assume-claims`).
    Assumed,
    /// Tests each claim, relations included, where it would be stated (and a result at each
    /// return), a false one halting `a native claim failed` (`--check-claims`): a run with no
    /// such halt shows none it reached was wrong.
    Checked,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sanitizer {
    Thread,
}

/// What the binary keeps of where its code came from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DebugInfo {
    None,
    /// DWARF line tables (`weir build -g`), the program's naming Weir lines and the runtime's C.
    LineTables,
}

/// What a build reports of LLVM's optimiser on stderr: a report only, since acceptance never
/// depends on the optimiser (design Principle 5).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Remarks {
    Off,
    /// `weir build -O --remarks`: each loop the loop vectorizer met, vectorized and at what
    /// width or why not, and each direct call of an `#[inline(always)]` function LLVM kept as a
    /// call, and why; in the program's own files, and std's too under `std` (`--remarks=all`).
    On {
        std: bool,
    },
}

/// A target feature switched on (`+name`) or off (`-name`) beside the CPU's own.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Feature {
    pub name: String,
    pub on: bool,
}

impl Feature {
    /// A comma-separated list of `+name` and `-name` items (`+avx2,-fma`).
    pub fn parse_list(list: &str) -> Result<Vec<Feature>, String> {
        (list.split(','))
            .map(|item| {
                let (on, name) = match item.split_at_checked(1) {
                    Some(("+", name)) => (true, name),
                    Some(("-", name)) => (false, name),
                    _ => {
                        return Err(format!(
                            "a target feature is `+name` or `-name`, not `{item}`"
                        ));
                    }
                };
                if name.is_empty()
                    || !(name.bytes()).all(|b| b.is_ascii_alphanumeric() || b"._-".contains(&b))
                {
                    return Err(format!("`{item}` names no target feature"));
                }
                Ok(Feature {
                    name: name.to_string(),
                    on,
                })
            })
            .collect()
    }
}

/// The machine the code is generated for: clang's default for the host unless a CPU (or
/// `native`, the host's own) or features are named.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Target<'a> {
    pub cpu: Option<&'a str>,
    pub features: &'a [Feature],
}

impl Target<'_> {
    pub const HOST: Target<'static> = Target {
        cpu: None,
        features: &[],
    };
}

/// What the build's target has that the emitter chooses an instruction by (decision 7490): one
/// built-in, whose result is already defined lane by lane, is emitted as a target instruction
/// where the target has it and as generic IR otherwise, so this never chooses a result. Read by
/// [`target_isa`] from the clang the build runs, with the build's own target flags; the default
/// is a target with none of them (`--emit-llvm`'s generic IR).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Isa {
    /// x86's SSE2 (`__SSE2__`, every x86-64 level): `pmaddwd` on 16 bytes.
    pub sse2: bool,
    /// x86's SSSE3 (`__SSSE3__`): `pshufb` and `pmaddubsw` on 16 bytes.
    pub ssse3: bool,
    /// x86's SSE4.1 (`__SSE4_1__`): `ptest` on 16 bytes.
    pub sse41: bool,
    /// x86's SSE4.2 and POPCNT (`__SSE4_2__`, `__POPCNT__`), x86-64-v2's sets past SSE4.1: the
    /// prelude's `Sse42`.
    pub sse42: bool,
    /// x86's AVX2 (`__AVX2__`): `vpshufb` on 32 bytes.
    pub avx2: bool,
    /// x86's FMA, F16C and MOVBE (`__FMA__`, `__F16C__`, `__MOVBE__`), x86-64-v3's sets beside
    /// AVX2 and the bit manipulation: with `avx2`, the prelude's `Avx2`.
    pub fma: bool,
    /// x86's BMI1, BMI2 and LZCNT (`__BMI__`, `__BMI2__`, `__LZCNT__`): the prelude's `Bmi2`.
    pub bmi2: bool,
    /// x86's AVX-512BW (`__AVX512BW__`): `vpshufb` on 64 bytes.
    pub avx512bw: bool,
    /// x86's AVX-512 F, CD, BW, DQ and VL (`__AVX512F__`, …): the prelude's `Avx512`.
    pub avx512: bool,
    /// AArch64's Advanced SIMD (`__aarch64__` and `__ARM_NEON`): `tbl` on 16 bytes.
    pub neon: bool,
}

impl Isa {
    /// The features named by `macros`, the output of `clang -E -dM` (one `#define NAME VALUE`
    /// per line).
    fn from_macros(macros: &str) -> Isa {
        let defined: std::collections::HashSet<&str> = (macros.lines())
            .filter_map(|l| l.strip_prefix("#define ")?.split_whitespace().next())
            .collect();
        let has = |m: &str| defined.contains(m);
        let avx512 = ["F", "CD", "BW", "DQ", "VL"];
        Isa {
            sse2: has("__SSE2__"),
            ssse3: has("__SSSE3__"),
            sse41: has("__SSE4_1__"),
            sse42: has("__SSE4_2__") && has("__POPCNT__"),
            avx2: has("__AVX2__"),
            fma: has("__FMA__") && has("__F16C__") && has("__MOVBE__"),
            bmi2: has("__BMI__") && has("__BMI2__") && has("__LZCNT__"),
            avx512bw: has("__AVX512BW__"),
            avx512: (avx512.iter()).all(|x| has(&format!("__AVX512{x}__"))),
            neon: has("__aarch64__") && has("__ARM_NEON"),
        }
    }

    /// The prelude's CPU features the target has (`Feature::bit`s): code built for it requires
    /// them, so a `Cpu` query of one folds to `true` (systems.md §18.4).
    pub fn cpu_features(self) -> u8 {
        let avx2 = self.avx2 && self.fma && self.sse42;
        let has = [
            (CpuFeature::Sse42, self.sse42),
            (CpuFeature::Avx2, avx2),
            (CpuFeature::Bmi2, self.bmi2),
            (CpuFeature::Avx512, self.avx512 && avx2),
        ];
        (has.into_iter()).fold(0, |acc, (f, on)| if on { acc | f.bit() } else { acc })
    }

    /// The ISA of a function compiled with the prelude's CPU features `bits` (`Feature::bit`s,
    /// inclusions taken, `MirFn::features`): the target's with those features and the
    /// instruction sets they bring, so such a function's instructions are chosen, and its `Cpu`
    /// queries folded, as for a target with them (systems.md §18.4).
    pub fn with_cpu_features(self, bits: u8) -> Isa {
        let has = |f: CpuFeature| bits & f.bit() != 0;
        let sse42 = has(CpuFeature::Sse42);
        let avx512 = has(CpuFeature::Avx512);
        Isa {
            ssse3: self.ssse3 || sse42,
            sse41: self.sse41 || sse42,
            sse42: self.sse42 || sse42,
            avx2: self.avx2 || has(CpuFeature::Avx2),
            fma: self.fma || has(CpuFeature::Avx2),
            bmi2: self.bmi2 || has(CpuFeature::Bmi2),
            avx512bw: self.avx512bw || avx512,
            avx512: self.avx512 || avx512,
            ..self
        }
    }
}

/// The [`Isa`] of `target` as the build's clang compiles for it: the predefined macros of
/// `clang <target flags> -E -dM -x c /dev/null`, asked once per process for each compiler and
/// set of flags.
pub fn target_isa(target: Target<'_>) -> Result<Isa, BuildError> {
    type Seen = Vec<((String, Vec<u8>, Vec<String>), Isa)>;
    static SEEN: Mutex<Seen> = Mutex::new(Vec::new());
    let Clang {
        cmd,
        version,
        mut platform,
    } = Clang::usable()?;
    platform.extend(target_flags(target).into_iter().map(Cow::into_owned));
    let key = (cmd, version, platform);
    if let Some((_, isa)) =
        (SEEN.lock().unwrap_or_else(|e| e.into_inner()).iter()).find(|(k, _)| *k == key)
    {
        return Ok(*isa);
    }
    let mut cmd = Command::new(&key.0);
    cmd.args(&key.2).args(["-E", "-dM", "-x", "c", "/dev/null"]);
    let out = run_clang(&key.0, &mut cmd)?;
    let isa = Isa::from_macros(&String::from_utf8_lossy(&out.stdout));
    (SEEN.lock().unwrap_or_else(|e| e.into_inner())).push((key, isa));
    Ok(isa)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BuildOpts<'a> {
    pub opt: OptLevel,
    pub sanitizer: Option<Sanitizer>,
    pub target: Target<'a>,
    pub debug: DebugInfo,
    pub remarks: Remarks,
    /// Libraries the link adds beside libc and libm, each passed as `-l<name>`.
    pub libs: &'a [String],
    /// `--confine`: the binary has the kernel enforce its root authority before `main` runs
    /// (systems.md §26).
    pub confine: bool,
    /// The entry's manifest says `runtime sealed`: the binary's runtime reads no `WEIR_`
    /// variable. Never a test's, whose outcome is read through `WEIR_RT=--report`.
    pub sealed: bool,
    /// `--check-claims`: each claim tested where it would be stated (`ClaimMode`).
    pub claims: ClaimMode,
    /// `--cost-report`: lowering notes what each instance costs (`cost::Report`); the IR is the
    /// same.
    pub cost: bool,
    /// `--lib`: a library of the program's exports, not an executable.
    pub library: Option<Library<'a>>,
}

/// The library `weir build --lib` makes (systems.md §29).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Library<'a> {
    pub kind: LibraryKind,
    /// Its C names' prefix: its host's hook for a panic is `<name>_panic`.
    pub name: &'a str,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LibraryKind {
    Shared,
    Static,
}

impl LibraryKind {
    /// Of `--lib`'s operand.
    pub fn from_name(name: &str) -> Option<LibraryKind> {
        match name {
            "shared" => Some(LibraryKind::Shared),
            "static" => Some(LibraryKind::Static),
            _ => None,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            LibraryKind::Shared => "shared",
            LibraryKind::Static => "static",
        }
    }

    /// The file a library named `name` is without `-o`, which `cc -l<name>` finds.
    pub fn file(self, name: &str) -> String {
        match self {
            LibraryKind::Shared => format!("lib{name}.so"),
            LibraryKind::Static => format!("lib{name}.a"),
        }
    }
}

impl<'a> BuildOpts<'a> {
    /// No optimisation, sanitizer, debug information or remarks, for the host.
    pub const O0: BuildOpts<'static> = BuildOpts {
        opt: OptLevel::O0,
        sanitizer: None,
        target: Target::HOST,
        debug: DebugInfo::None,
        remarks: Remarks::Off,
        libs: &[],
        confine: false,
        sealed: false,
        claims: ClaimMode::Stated,
        cost: false,
        library: None,
    };

    pub(crate) fn artifact<'k>(
        self,
        load: Option<&'k crate::kept::Key>,
        instances: bool,
        product: crate::kept::build::Product<'_>,
    ) -> Option<crate::kept::build::Entry<'k>> {
        let load = load?;
        // Locations include the working directory and can materialize std sources on disk.
        if self.debug != DebugInfo::None || self.remarks != Remarks::Off || self.cost {
            return None;
        }
        let settings = format!("{self:?}:{instances}:{}", *KEEP_ELIDED);
        Some(crate::kept::build::Entry::new(load, &settings, product))
    }

    /// The source positions the program's IR must carry for these options, if any.
    pub fn locations(self, sources: &'a SourceMap) -> Option<Locations<'a>> {
        let kind = match (self.debug, self.remarks) {
            (DebugInfo::LineTables, _) => LocKind::LineTables,
            (DebugInfo::None, Remarks::On { .. }) => LocKind::Remarks,
            (DebugInfo::None, Remarks::Off) => return None,
        };
        Some(Locations {
            sources,
            kind,
            opt: self.opt,
        })
    }
}

/// Source positions in the emitted IR, resolved through `sources`.
#[derive(Clone, Copy, Debug)]
pub struct Locations<'a> {
    pub sources: &'a SourceMap,
    pub kind: LocKind,
    /// The optimisation the IR is compiled under, which debuggers read as the subprograms'.
    pub opt: OptLevel,
}

/// What the binary keeps of the IR's locations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocKind {
    /// DWARF line tables (`weir build -g`).
    LineTables,
    /// Locations for LLVM's remarks only: no DWARF is emitted (clang's location tracking).
    Remarks,
}

/// What [`emit_llvm`] does beyond lowering.
#[derive(Clone, Copy, Debug)]
pub struct EmitOpts<'a> {
    /// The program's source map: a root panic's halt names its site (decision 4441).
    pub sources: &'a SourceMap,
    /// Marks every function for this sanitizer's instrumentation.
    pub sanitizer: Option<Sanitizer>,
    /// The root function the binary runs: `main` when `None`, else that `#[test]`.
    pub entry: Option<&'a str>,
    /// The source positions the IR carries as debug metadata.
    pub locations: Option<Locations<'a>>,
    /// What the target has that an instruction is chosen by; [`Isa::default`] for generic IR.
    pub isa: Isa,
    /// The build's `--target-feature`s: an instance compiled with a CPU feature names them
    /// again in its `"target-features"`, which replaces the target's (systems.md §18.4).
    pub target_features: &'a [Feature],
    /// C `main` calls `weir_rt_confine` with the program's [`confine::Authority`] after
    /// `weir_rt_init` (systems.md §26).
    pub confine: bool,
    /// C `main` starts the runtime with `weir_rt_init_sealed` (`BuildOpts::sealed`).
    pub sealed: bool,
    /// The optimisation level the IR is compiled at: functions lowering marks `alwaysinline`
    /// (closures, drop glue, tail clauses, `with` bodies) are only so when optimising, since at
    /// `-O0` the inliner's copies cost clang more than the calls (decision 10619).
    pub opt: OptLevel,
    /// What the IR does with the checker's claims (`ClaimMode`).
    pub claims: ClaimMode,
    /// Hints on lowered units as if their user had written them (`HintAll`); `None` in every
    /// build.
    pub hint_all: Option<HintAll>,
    /// Report what each instance costs (`Emitted::cost`), which changes no IR.
    pub cost: bool,
    /// The module is this library's: no C `main`, `entry` is not read.
    pub library: Option<Library<'a>>,
}

/// Hints the native differentials put on a lowered program's units as if the user had written
/// them, before the `always` budget and the `-O0` reset: a hint changes no output, so each such
/// build prints what the unhinted one prints. For tests only; no option of `weir` sets it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HintAll {
    /// `hint` on every unit.
    Every(crate::syntax::InlineHint),
    /// `#[inline(always)]` on the units whose symbol, hashed with `seed`, is 0 modulo `one_in`.
    AlwaysSample { seed: u64, one_in: u64 },
}

impl HintAll {
    /// Marks `prog`'s units as hinted, as the hint on its origin, one made for a unit with none.
    fn mark(self, prog: &mut mir::MirProgram) {
        use crate::syntax::InlineHint;
        let pick = |name: &str| match self {
            HintAll::Every(h) => Some(h),
            HintAll::AlwaysSample { seed, one_in } => {
                // FNV-1a, then SplitMix64's finaliser.
                let mut z = (name.bytes()).fold(0xcbf2_9ce4_8422_2325 ^ seed, |h, b| {
                    (h ^ u64::from(b)).wrapping_mul(0x100_0000_01b3)
                });
                z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
                z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
                ((z ^ (z >> 31)) % one_in == 0).then_some(InlineHint::Always)
            }
        };
        let mut at: std::collections::HashMap<String, usize> = (prog.origins.iter().enumerate())
            .map(|(i, o)| (o.sym.clone(), i))
            .collect();
        for f in &mut prog.fns {
            let Some(hint) = pick(&f.name) else {
                continue;
            };
            f.inline = hint.into();
            let i = *at.entry(f.name.clone()).or_insert_with(|| {
                prog.origins.push(mir::Origin {
                    sym: f.name.clone(),
                    item: f.name.clone(),
                    at: crate::syntax::Span::default(),
                    hint: None,
                });
                prog.origins.len() - 1
            });
            prog.origins[i].hint = Some(hint);
        }
    }
}

impl<'a> EmitOpts<'a> {
    /// `main`'s binary, with no sanitizer, no debug metadata and generic IR (no target's
    /// instruction).
    pub fn new(sources: &'a SourceMap) -> Self {
        EmitOpts {
            sources,
            sanitizer: None,
            entry: None,
            locations: None,
            isa: Isa::default(),
            target_features: &[],
            confine: false,
            sealed: false,
            opt: OptLevel::O2,
            claims: ClaimMode::Stated,
            hint_all: None,
            cost: false,
            library: None,
        }
    }

    /// What a build with `opts` emits: its sanitizer, optimisation level, target features and
    /// confinement, for instruction sets `isa`, with debug metadata at `locations`.
    pub fn for_build(
        opts: BuildOpts<'a>,
        sources: &'a SourceMap,
        isa: Isa,
        locations: Option<Locations<'a>>,
    ) -> Self {
        EmitOpts {
            sources,
            sanitizer: opts.sanitizer,
            entry: None,
            locations,
            isa,
            target_features: opts.target.features,
            confine: opts.confine,
            sealed: opts.sealed,
            opt: opts.opt,
            claims: opts.claims,
            hint_all: None,
            cost: opts.cost,
            library: opts.library,
        }
    }
}

/// A lowered program: its LLVM IR, each `par` site's verdict (threaded, or on one thread
/// because of the named handler), its native instances per source item, the source items its
/// units instantiate, the root authority its device ops add up to, the `always` hints the
/// budget demoted, and the units still `always` by the user's hint (symbol, function or
/// clause), whose kept calls `--remarks` lists.
#[derive(Debug)]
pub struct Emitted {
    pub ir: String,
    pub pars: Vec<mir::ParVerdict>,
    pub instances: Vec<mir::InstanceCount>,
    pub reached: manifest::Reached,
    pub authority: confine::Authority,
    pub demoted: Vec<budget::Demoted>,
    pub always: Vec<(String, String)>,
    /// The C symbols of the program's exports (W-Export).
    pub exports: Vec<String>,
    /// What each instance costs, when `EmitOpts::cost` asked.
    pub cost: Option<cost::Report>,
}

/// An item with more native instances than this under one choice of its type arguments gets a
/// note from `weir build`: each closure literal and handler tuple an item is called with
/// specialises it, and wrapping a callback that may suspend doubles that per level (advrev2
/// CostModel finding 5); 64 is past the review's realistic middleware depths, and a
/// `Box<dyn Fn …>` parameter makes the item one. Instances its type arguments make are the
/// generic's own, which no `dyn` parameter folds, and are not counted towards it.
pub const INSTANCE_NOTE: usize = 64;

/// Lowers an accepted program (`Analysis::accepted`) to textual LLVM IR.
pub fn emit_llvm(prog: &Index<'_>, opts: EmitOpts<'_>) -> Result<Emitted, Outside> {
    let root = match opts.library {
        Some(_) => lower::Root::Exports,
        None => lower::Root::Fn(opts.entry.unwrap_or("main")),
    };
    let (mut mir, cost) = lower::lower(prog, opts.sources, root, opts.cost)?;
    if let Some(all) = opts.hint_all {
        all.mark(&mut mir);
    }
    // At `-O0` the user's hints go with lowering's own marks; else the user's `always` marks
    // are held to the budget.
    let demoted = if opts.opt.optimising() {
        budget::apply(&mut mir, budget::BUDGET)
    } else {
        for f in &mut mir.fns {
            f.inline = mir::Inline::Auto;
        }
        Vec::new()
    };
    let mut always = Vec::new();
    if (mir.origins.iter()).any(|o| o.hint == Some(crate::syntax::InlineHint::Always)) {
        let inlined: std::collections::HashSet<&str> = (mir.fns.iter())
            .filter(|f| f.inline == mir::Inline::Always)
            .map(|f| f.name.as_str())
            .collect();
        always = (mir.origins.iter())
            .filter(|o| {
                o.hint == Some(crate::syntax::InlineHint::Always) && inlined.contains(&*o.sym)
            })
            .map(|o| (o.sym.clone(), o.item.clone()))
            .collect();
    }
    let cost = cost.map(|c| {
        let file = opts.sources.name(FileId::USER);
        cost::report(&mir, &c, (opts.sources, opts.isa.cpu_features()), file)
    });
    if opts.opt.optimising() {
        passes::loops::merge(&mut mir.fns, &mir.layouts);
        passes::loops::count(&mut mir.fns, &mir.layouts);
    }
    let exports = (mir.fns.iter())
        .filter(|f| f.roles.has(mir::FnRoles::EXPORT))
        .map(|f| f.name.clone())
        .collect();
    let pars = std::mem::take(&mut mir.pars);
    let instances = std::mem::take(&mut mir.instances);
    let reached = std::mem::take(&mut mir.reached);
    Ok(Emitted {
        ir: llvm::emit(&mir, opts),
        pars,
        instances,
        reached,
        authority: mir.authority,
        demoted,
        always,
        exports,
        cost,
    })
}

/// A built program: what lowering reported, the instruction sets the target was compiled with,
/// and what clang wrote to stderr compiling it (remarks, and warnings such as a target feature
/// it does not know), as [`report`] tidies it.
#[derive(Debug)]
pub struct Built {
    pub pars: Vec<mir::ParVerdict>,
    pub instances: Vec<mir::InstanceCount>,
    pub reached: manifest::Reached,
    pub authority: confine::Authority,
    pub demoted: Vec<budget::Demoted>,
    pub isa: Isa,
    pub clang: String,
    pub cost: Option<cost::Report>,
}

/// Compiles `prog`, whose source map is `sources`, to a native executable, or `opts`' library, at
/// `out_path` using the system `clang`.
pub fn build_executable(
    prog: &Index<'_>,
    sources: &SourceMap,
    out_path: &Path,
    opts: BuildOpts<'_>,
) -> Result<Built, BuildError> {
    Build::new(opts)?
        .build(prog, sources, out_path)
        .map(|(built, _)| built)
}

/// Resolve the target once, before either reusing the units or emitting their replacement.
pub(crate) struct Build<'a> {
    opts: BuildOpts<'a>,
    isa: Isa,
    clang: Clang,
}

impl<'a> Build<'a> {
    pub(crate) fn new(opts: BuildOpts<'a>) -> Result<Self, BuildError> {
        refuse_confine(opts)?;
        Ok(Self {
            opts,
            isa: target_isa(opts.target)?,
            clang: Clang::for_objects(opts.target)?,
        })
    }

    pub(crate) fn entry<'k>(
        &self,
        load: Option<&'k crate::kept::Key>,
        instances: bool,
    ) -> Option<crate::kept::build::Entry<'k>> {
        if !cgu::splittable(self.opts) {
            return None;
        }
        let load = load?;
        self.opts.artifact(
            Some(load),
            instances,
            crate::kept::build::Product::Objects {
                isa: &format!("{:?}", self.isa),
                driver: &self.clang.cmd,
                version: &self.clang.version,
            },
        )
    }

    pub(crate) fn relink(&self, keys: &[u8], out: &Path) -> Result<Option<String>, BuildError> {
        cgu::relink(&self.clang, keys, out, self.opts)
            .map(|log| log.map(|s| report(&s, Remarks::Off, &[])))
    }

    pub(crate) fn build(
        &self,
        prog: &Index<'_>,
        sources: &SourceMap,
        out_path: &Path,
    ) -> Result<(Built, Option<Vec<u8>>), BuildError> {
        let Self {
            opts,
            isa,
            ref clang,
        } = *self;
        let emitted = emit_llvm(
            prog,
            EmitOpts::for_build(opts, sources, isa, opts.locations(sources)),
        )
        .map_err(BuildError::OutsideSlice)?;
        let (stderr, keys) = if cgu::eligible(&emitted.ir, opts) {
            cgu::compile(clang, &emitted.ir, out_path, opts)?
        } else {
            let made = compile_with(clang, &emitted.ir, &emitted.exports, out_path, opts)?;
            (made, None)
        };
        let clang = report(&stderr, opts.remarks, &emitted.always);
        Ok((
            Built {
                pars: emitted.pars,
                instances: emitted.instances,
                reached: emitted.reached,
                authority: emitted.authority,
                demoted: emitted.demoted,
                isa,
                clang,
                cost: emitted.cost,
            },
            keys,
        ))
    }
}

/// clang's stderr from a successful compile, each line once (a loop inlined into several
/// callers is several loops, reported alike). A remark at a position clang's own source
/// manager does not hold, as every Weir one is, reads `remark: path:line:col: message`; it is
/// written position first, as weir's diagnostics are, and dropped under `--remarks` without
/// `=all` when the path is std's copy on disk (`stdlib::disk_path`): std's loops are not the
/// program's to change. The inliner's missed calls (`-Rpass-missed=inline`) are kept only for
/// a callee in `always` (symbol, function or clause: the user's `#[inline(always)]`), named
/// as the program does, each call once.
fn report(stderr: &str, remarks: Remarks, always: &[(String, String)]) -> String {
    let own = remarks == Remarks::On { std: false };
    let std_dir = own.then(crate::stdlib::on_disk).and_then(Result::ok);
    let mut seen = std::collections::HashSet::new();
    // A kept call is named by both of LLVM's inliners.
    let mut kept = std::collections::HashSet::new();
    let mut out = String::with_capacity(stderr.len());
    for line in stderr.lines().filter(|l| seen.insert(*l)) {
        let positioned = (line.strip_prefix("remark: "))
            .and_then(|rest| rest.split_once(": "))
            .filter(|(at, _)| {
                let mut parts = at.rsplitn(3, ':');
                let numeric = |p: Option<&str>| p.is_some_and(|n| n.parse::<u32>().is_ok());
                numeric(parts.next()) && numeric(parts.next()) && parts.next().is_some()
            });
        let Some((at, message)) = positioned else {
            if !line.ends_with(MISSED_INLINE) {
                let _ = writeln!(out, "{line}");
            }
            continue;
        };
        if std_dir.is_some_and(|d| Path::new(at).starts_with(d)) {
            continue;
        }
        let Some(message) = message.strip_suffix(MISSED_INLINE) else {
            let _ = writeln!(out, "{at}: remark: {message}");
            continue;
        };
        let Some((callee, why)) = kept_call(message) else {
            continue;
        };
        let Some((_, item)) = always.iter().find(|(sym, _)| sym == callee) else {
            continue;
        };
        if kept.insert((at, item, why)) {
            let _ = writeln!(
                out,
                "{at}: remark: `{item}` is #[inline(always)] and is not inlined ({why})"
            );
        }
    }
    out
}

/// The tag clang ends an inliner's missed-call remark with.
const MISSED_INLINE: &str = " [-Rpass-missed=inline]";

/// The callee and the reason of an inliner's missed-call remark, in either form LLVM 23 writes
/// one (review P3-9): the always-inliner's `'callee, is not inlined intocaller': reason` (the
/// text as LLVM 37b8e76 writes it) and the inliner's `'callee' not inlined into 'caller'
/// because … (cost=never): reason`.
fn kept_call(message: &str) -> Option<(&str, &str)> {
    let rest = message.strip_prefix('\'')?;
    if let Some((callee, tail)) = rest.split_once(", is not inlined into") {
        return Some((callee, tail.split_once("': ")?.1));
    }
    let (callee, tail) = rest.split_once("' not inlined into '")?;
    Some((callee, tail.rsplit_once(": ")?.1))
}

/// The exit status of a native run whose `--report` output is `stdout`, from its outcome line
/// (decision 4211; the same with or without `--report`): `exit <code>` its code, a value 0, a
/// halt or an unwind `Exit::Failed`, an inconclusive run `Exit::Inconclusive`; `None` when
/// no line is an outcome (the run ended on a signal).
pub fn report_status(stdout: &str) -> Option<i32> {
    use crate::exit::Exit;
    let outcome = stdout.lines().find_map(|l| l.strip_prefix("outcome: "))?;
    let exit = match outcome.split_once(' ').map_or(outcome, |(head, _)| head) {
        "exit" => return outcome["exit ".len()..].parse().ok(),
        "value" => Exit::Ok,
        "inconclusive" => Exit::Inconclusive,
        _ => Exit::Failed,
    };
    Some(i32::from(exit.code()))
}

/// `weir test --native`: builds `prog` with its `#[test]` `entry` as the binary's root function,
/// in a scratch directory, and runs the binary once with `--report`, its output captured; a
/// nonempty `coins` is its `--coins` path, its first choices (a path that pauses a task the
/// runtime refuses, as it would from `weir explore`'s output). Both reach the runtime through
/// `WEIR_RT` (decision 4503).
pub fn run_test(
    prog: &Index<'_>,
    sources: &SourceMap,
    entry: &str,
    coins: &crate::coins::CoinPath,
    opts: BuildOpts<'_>,
) -> Result<Output, BuildError> {
    let emit = EmitOpts {
        entry: Some(entry),
        ..EmitOpts::for_build(opts, sources, target_isa(opts.target)?, None)
    };
    let ir = emit_llvm(prog, emit).map_err(BuildError::OutsideSlice)?.ir;
    let tmp = Scratch::in_temp("test")?;
    let bin = tmp.path().join("test");
    compile_llvm(&ir, &bin, opts)?;
    let mut cmd = Command::new(&bin);
    let mut rt = String::from("--report");
    if *coins != crate::coins::CoinPath::default() {
        rt.push_str(&format!(" --coins {coins}"));
    }
    cmd.env("WEIR_RT", rt);
    cmd.output()
        .map_err(|e| io_err("cannot run", &bin, e).into())
}

/// Compiles textual LLVM IR + the runtime (`rt.c`, `rt_dev.c`) into an executable at `out_path`;
/// returns what clang wrote to stderr compiling the IR.
pub fn compile_llvm(ir: &str, out_path: &Path, opts: BuildOpts<'_>) -> Result<String, BuildError> {
    refuse_confine(opts)?;
    compile_with(&Clang::for_objects(opts.target)?, ir, &[], out_path, opts)
}

/// `--confine` on a host whose kernel has no confinement the runtime installs (seccomp and
/// Landlock: Linux on x86_64 and aarch64), refused before anything is compiled.
fn refuse_confine(opts: BuildOpts<'_>) -> Result<(), BuildError> {
    if opts.confine && !confine::SUPPORTED {
        return Err(BuildError::CompileFailed(confine::UNSUPPORTED.into()));
    }
    Ok(())
}

/// What clang is told of a program's loops where it optimises for speed.
const LOOPS: [&str; 3] = [
    "-falign-loops=64",
    // The turns an unrolled loop leaves over are taken before it. After it, LLVM's strength
    // reduction keeps what the last of them asks up to date in every turn: bench/iter's chain took
    // 5% more instructions for its last square, its `yield`s 10% (decision 17031).
    "-mllvm",
    "-unroll-runtime-epilog=false",
];

fn compile_with(
    clang: &Clang,
    ir: &str,
    exports: &[String],
    out_path: &Path,
    opts: BuildOpts<'_>,
) -> Result<String, BuildError> {
    let tmp = Scratch::in_temp("build")?;
    let rt = runtime_objects(clang, opts, tmp.owner())?;
    let ll_path = tmp.write("prog.ll", ir.as_bytes())?;
    let mut cmd = Command::new(&clang.cmd);
    cmd.args(flags(clang, opts).iter().map(|f| f.as_ref()));
    match opts.opt {
        // The program's loops start on a 64-byte boundary, so the fetch windows a loop spans
        // follow from its own size, not from how much code the linker put before it: at clang's
        // default 16 bytes, a runtime importing more libc functions (a longer `.plt`) moved
        // ring_audio's 98-byte vector loop across a third window, +23% cycles (decision 4400).
        // The runtime's cached objects keep the default: aligning theirs too added 8–9% to a
        // binary's text.
        OptLevel::O1 | OptLevel::O2 | OptLevel::O3 => {
            cmd.args(LOOPS);
        }
        // A level that asks for size pads no loop, and `-O0` lays none out.
        OptLevel::O0 | OptLevel::Os | OptLevel::Oz => {}
    }
    if opts.remarks != Remarks::Off {
        // The runtime's objects are cached, so only the program's own loops and calls are
        // reported; `report` keeps the missed calls of `always` callees. clang keeps only the
        // last of each `-Rpass…=` flag, so the two passes are one pattern, anchored: the pattern
        // is searched in each pass's name, and an unanchored `inline` also takes `inline-cost`'s
        // remarks of every recursive call, named as the IR names functions.
        cmd.args([
            "-Rpass=loop-vectorize",
            "-Rpass-missed=^(loop-vectorize|inline)$",
            "-Rpass-analysis=loop-vectorize",
        ]);
    }
    cmd.arg(&ll_path).args(&rt);
    match opts.library {
        None => link(&clang.cmd, &mut cmd, opts, out_path),
        Some(lib) => library::make(clang, cmd, opts, lib, exports, &tmp, out_path),
    }
}

fn link(
    clang: &str,
    cmd: &mut Command,
    opts: BuildOpts<'_>,
    out_path: &Path,
) -> Result<String, BuildError> {
    let libs = opts.libs.iter().map(|l| format!("-l{l}"));
    if cfg!(target_os = "macos") {
        // ld64's `-dead_strip` is `--gc-sections` for Mach-O, each function and object its own
        // atom; `used` keeps a runtime function as `retain` does. libm is part of libSystem,
        // which every binary loads, so the link names no `-lm`.
        cmd.arg("-Wl,-dead_strip").args(libs);
    } else {
        // `frem`, `llvm.fma` and the rounding intrinsics may lower to libm calls, and the
        // runtime makes none: `--as-needed` records libm only when something before it
        // references one of its symbols, so a program with no such call loads no libm at
        // start. GNU ld decides at `-lm`, so it comes after the `link` libraries (one of which
        // may call libm), which keep the default `--no-as-needed`: each is recorded as the
        // program names it.
        cmd.arg("-Wl,--gc-sections").args(libs).args([
            "-Wl,--as-needed",
            "-lm",
            "-Wl,--no-as-needed",
        ]);
    }
    cmd.arg("-o").arg(out_path);
    let out = run_clang(clang, cmd)?;
    Ok(String::from_utf8_lossy(&out.stderr).into_owned())
}

/// Runs `clang -O2 -S -emit-llvm` on `ir` and returns the optimised LLVM IR text.
pub fn optimise_llvm(ir: &str) -> Result<String, BuildError> {
    let clang = Clang::usable()?;
    let tmp = Scratch::in_temp("opt")?;
    let ll_in = tmp.write("in.ll", ir.as_bytes())?;
    let ll_out = tmp.path().join("out.ll");
    let mut cmd = Command::new(&clang.cmd);
    cmd.args(&clang.platform)
        .args(["-O2", "-S", "-emit-llvm", "-Wno-override-module"])
        .arg(&ll_in)
        .arg("-o")
        .arg(&ll_out);
    run_clang(&clang.cmd, &mut cmd)?;
    std::fs::read_to_string(&ll_out).map_err(|e| io_err("cannot read", &ll_out, e).into())
}

/// `clang --version` of compiler `clang`, asked once per process.
fn clang_version(clang: &str) -> Result<Vec<u8>, BuildError> {
    static SEEN: Mutex<Vec<(String, Vec<u8>)>> = Mutex::new(Vec::new());
    let mut seen = SEEN.lock().unwrap_or_else(|e| e.into_inner());
    if let Some((_, v)) = seen.iter().find(|(c, _)| c == clang) {
        return Ok(v.clone());
    }
    let v = run_clang(clang, Command::new(clang).arg("--version"))?.stdout;
    seen.push((clang.to_string(), v.clone()));
    Ok(v)
}

/// The C compiler `weir build` runs: `WEIR_CLANG`, else `clang` on `PATH`.
pub fn clang() -> String {
    std::env::var("WEIR_CLANG").unwrap_or_else(|_| "clang".into())
}

/// The oldest LLVM release whose clang `weir build` runs, as (major, minor): `carryless_mul`
/// lowers to `@llvm.clmul`, which LLVM 23 introduced (and clang 21's binaries differ from the
/// interpreter in `float_signed_zero_differential` and `simd_ops_differential`); and LLVM's
/// inliners keep a call of an `alwaysinline` function whose CPU features its caller lacks, and
/// check the calls it makes, from 23.1.0 on (LLVM 7bdca28 and 37b8e76, July 2026), which a
/// `23.0.0git` trunk build may predate (the review's P3-5).
const MIN_CLANG: (u32, u32) = (23, 1);

/// `MIN_CLANG` as a message writes it.
const MIN_CLANG_TEXT: &str = "23.1";

/// What `clang --version` says the compiler is.
#[derive(Clone, Debug, PartialEq, Eq)]
enum ClangVersion {
    /// An LLVM release (`clang version 23.1.4`, `Ubuntu clang version 18.1.3 (1ubuntu1)`): its
    /// major and minor numbers (0 when it names none) and its text.
    Llvm { at: (u32, u32), version: String },
    /// Apple's clang, numbered by Xcode's releases, not LLVM's.
    Apple { version: String },
}

impl ClangVersion {
    /// Reads the line `[<distributor> ]clang version <major>[.<minor>…]` of `text`.
    fn parse(text: &str) -> Option<ClangVersion> {
        let (vendor, rest) = text.lines().find_map(|l| l.split_once("clang version "))?;
        let version = rest.split_whitespace().next()?.to_string();
        // A part's leading digits: `0git` is 0.
        let number =
            |p: &str| p[..p.find(|c: char| !c.is_ascii_digit()).unwrap_or(p.len())].parse::<u32>();
        let mut parts = version.splitn(3, '.');
        let major = number(parts.next()?).ok()?;
        let minor = match parts.next() {
            Some(p) => number(p).ok()?,
            None => 0,
        };
        Some(match vendor.trim() {
            "Apple" => ClangVersion::Apple { version },
            _ => ClangVersion::Llvm {
                at: (major, minor),
                version,
            },
        })
    }

    /// Why `weir build` does not run this compiler, invoked as `cmd`; `None` when it does.
    fn refusal(&self, cmd: &str) -> Option<String> {
        match self {
            ClangVersion::Llvm { at, .. } if *at >= MIN_CLANG => None,
            ClangVersion::Llvm { version, .. } => Some(format!(
                "weir build needs clang {MIN_CLANG_TEXT} or newer; found clang {version} \
                 (`{cmd}`); set WEIR_CLANG to a newer one"
            )),
            ClangVersion::Apple { version } => Some(format!(
                "weir build needs LLVM's clang {MIN_CLANG_TEXT} or newer; found Apple clang \
                 {version} (`{cmd}`), which Apple numbers by its own releases; set WEIR_CLANG \
                 to an LLVM clang"
            )),
        }
    }
}

/// Linux (io_uring or epoll) and 64-bit Intel and Apple Silicon Macs (kqueue).
const HOST_BUILDS: bool = cfg!(any(
    target_os = "linux",
    all(
        target_os = "macos",
        any(target_arch = "x86_64", target_arch = "aarch64")
    )
));

/// A compiler `weir build` runs: LLVM's clang at `MIN_CLANG` or newer.
struct Clang {
    cmd: String,
    /// Its `--version` output, then on macOS the platform's key (`apple::Platform::key`): part
    /// of every cached object's key.
    version: Vec<u8>,
    /// What every compile and link passes for the host's platform beyond the build's options:
    /// on macOS the SDK and the deployment target (`apple::Platform::flags`), else nothing.
    platform: Vec<String>,
}

impl Clang {
    // `native` is a different target on another host sharing the cache. Ask the driver for
    // its effective CPU and features with fixed paths, not a lossy subset of ISA macros.
    fn for_objects(target: Target<'_>) -> Result<Self, BuildError> {
        let mut clang = Self::usable()?;
        if target.cpu == Some("native") {
            let mut cmd = Command::new(&clang.cmd);
            cmd.args(&clang.platform)
                .args(target_flags(target).iter().map(|f| f.as_ref()))
                .args([
                    "-###",
                    "-ffile-compilation-dir=/",
                    "-x",
                    "ir",
                    "-c",
                    "/dev/null",
                    "-o",
                    "/dev/null",
                ]);
            clang
                .version
                .extend(run_clang(&clang.cmd, &mut cmd)?.stderr);
        }
        Ok(clang)
    }
    /// [`clang`], or why nothing can be built with it, before anything is compiled.
    fn usable() -> Result<Clang, BuildError> {
        if !HOST_BUILDS {
            return Err(BuildError::CompileFailed(
                "weir build requires Linux or macOS (Intel or Apple Silicon); check, run, \
                 explore, test, fmt and lsp work here"
                    .into(),
            ));
        }
        let cmd = clang();
        let mut version = clang_version(&cmd)?;
        let refusal = match ClangVersion::parse(&String::from_utf8_lossy(&version)) {
            Some(v) => v.refusal(&cmd),
            None => Some(format!(
                "weir build needs clang {MIN_CLANG_TEXT} or newer; `{cmd} --version` names no \
                 clang version; set WEIR_CLANG to a clang"
            )),
        };
        if let Some(why) = refusal {
            return Err(BuildError::ClangMissing(why));
        }
        let mut platform = Vec::new();
        if cfg!(target_os = "macos") {
            let p = apple::platform().map_err(BuildError::ClangMissing)?;
            version.extend(p.key);
            platform = p.flags;
        }
        Ok(Clang {
            cmd,
            version,
            platform,
        })
    }
}

/// The flags both the program and the runtime are compiled and linked with by `clang`.
fn flags<'a>(clang: &'a Clang, opts: BuildOpts<'a>) -> Vec<Cow<'a, str>> {
    let mut f: Vec<Cow<'a, str>> = vec![
        opts.opt.flag().into(),
        "-pthread".into(),
        "-Wno-override-module".into(),
        // With the link's `--gc-sections`: the runtime's objects are linked whole, so without
        // these every binary carried all of the runtime, used or not. (Mach-O's atoms need
        // neither, and clang accepts both there.)
        "-ffunction-sections".into(),
        "-fdata-sections".into(),
    ];
    f.extend(clang.platform.iter().map(|p| Cow::Borrowed(p.as_str())));
    f.extend(target_flags(opts.target));
    if opts.debug == DebugInfo::LineTables {
        f.push("-gline-tables-only".into());
    }
    if opts.sanitizer == Some(Sanitizer::Thread) {
        // `.ll` input is instrumented only where functions carry `sanitize_thread`.
        f.extend(["-fsanitize=thread".into(), "-g".into()]);
    }
    if opts.library.is_some() {
        f.push("-fPIC".into());
    }
    f
}

/// The flags naming the machine `target` is: its CPU and its features.
fn target_flags(target: Target<'_>) -> Vec<Cow<'_, str>> {
    let mut f: Vec<Cow<'_, str>> = Vec::new();
    if let Some(cpu) = target.cpu {
        // x86's clang names the CPU it generates for with `-march`, every other target `-mcpu`.
        let flag = if cfg!(any(target_arch = "x86", target_arch = "x86_64")) {
            "-march"
        } else {
            "-mcpu"
        };
        f.push(format!("{flag}={cpu}").into());
    }
    for feat in target.features {
        let sign = if feat.on { '+' } else { '-' };
        f.extend(["-Xclang".into(), "-target-feature".into(), "-Xclang".into()]);
        f.push(format!("{sign}{}", feat.name).into());
    }
    f
}

/// The runtime's objects (`rt.c`, `rt_dev.c`) compiled with `opts`' flags, once per runtime
/// sources, flags and compiler, in the per-user cache (`cache::cache_dir`; `owner` is the uid
/// this process creates files as): compiling them at `-O2` is about two thirds of building a
/// small program. Keyed by `clang --version` too, so an upgraded compiler never links a stale
/// object.
fn runtime_objects(
    clang: &Clang,
    opts: BuildOpts<'_>,
    owner: Option<u32>,
) -> Result<Vec<std::path::PathBuf>, BuildError> {
    const UNITS: [(&str, &str); 2] = [("rt", RT_C), ("rt_dev", RT_DEV_C)];
    let mut flags = flags(clang, opts);
    if opts.library.is_some() {
        flags.extend(library::RUNTIME_FLAGS.map(Cow::from));
    }
    let Clang {
        cmd: clang,
        version,
        ..
    } = clang;
    let mut h = DefaultHasher::new();
    (RT_C, RT_DEV_C, RT_DEV_H, &flags, clang, version).hash(&mut h);
    let key = format!("{:016x}", h.finish());
    let dir = cache::cache_dir(owner)?;
    let hits: Option<Vec<_>> = (UNITS.iter())
        .map(|(u, _)| cache::cached(&dir, u, &key))
        .collect();
    if let Some(objs) = hits {
        return Ok(objs);
    }
    // Built inside the cache directory, so each object is renamed into place on one file system.
    let tmp = Scratch::new(&dir, "rt")?;
    tmp.write("rt_dev.h", RT_DEV_H.as_bytes())?;
    let mut objs = Vec::with_capacity(UNITS.len());
    for (u, src) in UNITS {
        if let Some(obj) = cache::cached(&dir, u, &key) {
            objs.push(obj);
            continue;
        }
        let c = tmp.write(&format!("{u}.c"), src.as_bytes())?;
        let part = tmp.path().join(format!("{u}.o"));
        let mut cmd = Command::new(clang);
        cmd.args(flags.iter().map(|f| f.as_ref()));
        cmd.arg("-c").arg(&c).arg("-o").arg(&part);
        run_clang(clang, &mut cmd)?;
        objs.push(cache::store(&dir, &tmp, u, &key, &part)?);
    }
    drop(tmp);
    cache::sweep(&dir, owner, true);
    Ok(objs)
}

fn run_clang(clang: &str, cmd: &mut Command) -> Result<Output, BuildError> {
    let output = cmd.output().map_err(|e| {
        if e.kind() == std::io::ErrorKind::NotFound {
            BuildError::ClangMissing(format!("`{clang}` not found in PATH: {e}"))
        } else {
            BuildError::CompileFailed(format!("failed to invoke `{clang}`: {e}"))
        }
    })?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(BuildError::CompileFailed(format!(
            "`{clang}` failed ({}):\n{stderr}",
            output.status
        )));
    }
    Ok(output)
}

#[cfg(test)]
mod tests {
    use super::{ClangVersion, Isa};

    /// `clang -E -dM`'s macros name the features: each x86 level's, AArch64's (Advanced SIMD
    /// only with `__aarch64__`: 32-bit ARM's `tbl` is another instruction), SSE2 alone at the
    /// x86-64 baseline; a macro is matched by its whole name, never a prefix.
    #[test]
    fn isa_from_macros() {
        let isa = |defs: &[&str]| {
            let text: String = defs.iter().map(|d| format!("#define {d} 1\n")).collect();
            Isa::from_macros(&text)
        };
        let base = Isa {
            sse2: true,
            ..Isa::default()
        };
        assert_eq!(isa(&["__x86_64__", "__SSE2__"]), base);
        let v2 = Isa {
            ssse3: true,
            sse41: true,
            ..base
        };
        assert_eq!(isa(&["__SSE2__", "__SSSE3__", "__SSE4_1__"]), v2);
        let v3 = Isa { avx2: true, ..v2 };
        let v3_macros = [
            "__SSE2__",
            "__SSSE3__",
            "__SSE4_1__",
            "__AVX2__",
            "__AVX512F__",
        ];
        assert_eq!(isa(&v3_macros), v3);
        let v4 = Isa {
            avx512bw: true,
            ..v3
        };
        let v4_macros = [
            "__SSE2__",
            "__SSSE3__",
            "__SSE4_1__",
            "__AVX2__",
            "__AVX512BW__",
        ];
        assert_eq!(isa(&v4_macros), v4);
        // The prelude's CPU features (systems.md §18.4): each is its x86-64 level's whole set
        // (`Sse42` with POPCNT, `Avx2` with FMA, F16C and MOVBE, `Bmi2` with BMI1 and LZCNT,
        // `Avx512` all five of x86-64-v4's), and counts only with those its effect includes.
        let v2 = ["__SSE4_2__", "__POPCNT__"];
        let avx2 = ["__AVX2__", "__FMA__", "__F16C__", "__MOVBE__"];
        let bmi = ["__BMI__", "__BMI2__", "__LZCNT__"];
        let v3 = [&v2[..], &avx2, &bmi].concat();
        assert_eq!(isa(&v3).cpu_features(), 0b0111);
        assert_eq!(isa(&v2).cpu_features(), 0b0001);
        assert_eq!(isa(&v2[..1]).cpu_features(), 0);
        assert_eq!(isa(&[&v2[..], &bmi[1..]].concat()).cpu_features(), 0b0001);
        assert_eq!(isa(&[&v2[..], &bmi[..2]].concat()).cpu_features(), 0b0001);
        assert_eq!(isa(&avx2).cpu_features(), 0);
        assert_eq!(isa(&[&v2[..], &avx2[..3]].concat()).cpu_features(), 0b0001);
        let wide = [
            "__AVX512F__",
            "__AVX512CD__",
            "__AVX512BW__",
            "__AVX512DQ__",
            "__AVX512VL__",
        ];
        let v4 = [&v3[..], &wide].concat();
        assert_eq!(isa(&v4).cpu_features(), 0b1111);
        assert_eq!(isa(&v4[..v4.len() - 1]).cpu_features(), 0b0111);
        let neon = Isa {
            neon: true,
            ..Isa::default()
        };
        assert_eq!(isa(&["__aarch64__", "__ARM_NEON"]), neon);
        assert_eq!(isa(&["__arm__", "__ARM_NEON"]), Isa::default());
        assert_eq!(isa(&["__aarch64__", "__ARM_NEON_FP"]), Isa::default());
        let near = "#define __AVX2___X 1\n#undef __SSSE3__\n";
        assert_eq!(Isa::from_macros(near), Isa::default());
    }

    fn llvm(at: (u32, u32), version: &str) -> Option<ClangVersion> {
        let version = version.to_string();
        Some(ClangVersion::Llvm { at, version })
    }

    /// The version line as upstream, distributors and Apple write it, wherever it stands in
    /// the output; text naming no clang version parses to nothing.
    #[test]
    fn clang_version_parses() {
        let parse = ClangVersion::parse;
        let upstream = "clang version 23.1.4\nTarget: x86_64-pc-linux-gnu\nThread model: posix\n";
        assert_eq!(parse(upstream), llvm((23, 1), "23.1.4"));
        let ubuntu = "Ubuntu clang version 18.1.3 (1ubuntu1)\nTarget: x86_64-pc-linux-gnu\n";
        assert_eq!(parse(ubuntu), llvm((18, 1), "18.1.3"));
        assert_eq!(
            parse("Debian clang version 21.1.8 (3+b1)"),
            llvm((21, 1), "21.1.8")
        );
        let trunk = "clang version 23.0.0git (https://github.com/llvm/llvm-project 0a1b2c3)";
        assert_eq!(parse(trunk), llvm((23, 0), "23.0.0git"));
        assert_eq!(
            parse("a wrapper's banner\nHomebrew clang version 22.1.0\n"),
            llvm((22, 1), "22.1.0")
        );
        assert_eq!(parse("clang version 100"), llvm((100, 0), "100"));
        assert_eq!(parse("clang version 23.12git"), llvm((23, 12), "23.12git"));
        let apple = "Apple clang version 17.0.0 (clang-1700.0.13.3)\nTarget: arm64-apple-darwin\n";
        let version = "17.0.0".to_string();
        assert_eq!(parse(apple), Some(ClangVersion::Apple { version }));
        for none in [
            "",
            "cc (GCC) 15.2.1 20260103",
            "clang version ",
            "clang version x.1",
            "clang version .5",
            "clang version 23.x",
            "clang version 99999999999.0",
            "clang version 23.99999999999",
        ] {
            assert_eq!(parse(none), None, "{none:?}");
        }
    }

    /// LLVM's clang from 23.1 on is run; an older one (a 23.0 trunk build among them) and
    /// Apple's are refused, each in one line naming what was found, what is needed and the
    /// command that answered.
    #[test]
    fn clang_refusals() {
        let refusal = |text: &str| ClangVersion::parse(text).unwrap().refusal("clang");
        assert_eq!(refusal("clang version 23.1.0"), None);
        assert_eq!(refusal("clang version 23.2.0git"), None);
        assert_eq!(refusal("clang version 24.0.0git"), None);
        let older = |found: &str| {
            format!(
                "weir build needs clang 23.1 or newer; found clang {found} (`clang`); set \
                 WEIR_CLANG to a newer one"
            )
        };
        for found in ["18.1.3", "22.1.8", "23.0.0git", "23"] {
            let text = format!("Ubuntu clang version {found} (1ubuntu1)");
            assert_eq!(refusal(&text), Some(older(found)), "{found}");
        }
        assert_eq!(
            refusal("Apple clang version 23.1.0 (clang-2300.0.1)").as_deref(),
            Some(
                "weir build needs LLVM's clang 23.1 or newer; found Apple clang 23.1.0 \
                 (`clang`), which Apple numbers by its own releases; set WEIR_CLANG to an LLVM \
                 clang"
            )
        );
    }

    /// `--remarks` names each call of a user's `always` function LLVM kept once, by its Weir
    /// name and line, from both forms LLVM 23.1.5 writes (`clang -O2 -Rpass-missed=inline` on
    /// the review's `ll/a.ll` and `ll/mut.ll`), and drops the inliner's other missed calls; a
    /// loop's remark and a warning pass as before.
    #[test]
    fn report_lists_kept_always_calls() {
        let tag = " [-Rpass-missed=inline]";
        let stderr = [
            "warning: overriding the module target triple [-Woverride-module]".to_string(),
            format!("remark: p.w:9:5: 'w.fn_wide.6, is not inlined intow.fn_base.3': conflicting target features{tag}"),
            format!("remark: p.w:9:5: 'w.fn_wide.6' not inlined into 'w.fn_base.3' because it should never be inlined (cost=never): conflicting target features{tag}"),
            format!("remark: p.w:4:12: 'w.fn_rec.2' not inlined into 'w.fn_rec.2' because it should never be inlined (cost=never): recursive call{tag}"),
            format!("remark: p.w:7:3: 'w.fn_big.4' not inlined into 'w.fn_main.1' because too costly to inline (cost=310, threshold=225){tag}"),
            format!("remark: <unknown>:0:0: 'w.fn_wide.6' not inlined into 'w.fn_x.9' because it should never be inlined (cost=never): conflicting target features{tag}"),
            "remark: p.w:2:5: vectorized loop (vectorization width: 2, interleaved count: 2) [-Rpass=loop-vectorize]".to_string(),
        ]
        .join("\n");
        let always = [
            ("w.fn_wide.6".to_string(), "wide".to_string()),
            ("w.fn_rec.2".to_string(), "rec".to_string()),
        ];
        let got = super::report(&stderr, super::Remarks::On { std: true }, &always);
        assert_eq!(
            got,
            "warning: overriding the module target triple [-Woverride-module]\n\
             p.w:9:5: remark: `wide` is #[inline(always)] and is not inlined (conflicting target features)\n\
             p.w:4:12: remark: `rec` is #[inline(always)] and is not inlined (recursive call)\n\
             <unknown>:0:0: remark: `wide` is #[inline(always)] and is not inlined (conflicting target features)\n\
             p.w:2:5: remark: vectorized loop (vectorization width: 2, interleaved count: 2) [-Rpass=loop-vectorize]\n"
        );
    }

    /// A remark is moved behind its position only when that is `file:line:col`: a position
    /// missing its file or its column, or with a line that is no number, passes as written.
    #[test]
    fn report_positions_only_file_line_col() {
        let unpositioned = ["remark: p.w:5: m", "remark: 3:5: m", "remark: p.w:x:5: m"];
        let stderr = [&unpositioned[..], &["remark: p.w:3:5: m"]]
            .concat()
            .join("\n");
        let got = super::report(&stderr, super::Remarks::On { std: true }, &[]);
        let want = format!("{}\np.w:3:5: remark: m\n", unpositioned.join("\n"));
        assert_eq!(got, want);
    }
}
