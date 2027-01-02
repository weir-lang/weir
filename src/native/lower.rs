//! Lowering from checked Core W to MIR: static capability dispatch, monomorphisation,
//! handler frames, abort return flags and drop glue.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write as _;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use crate::SourceMap;
use crate::check::{Alias, Index, Role, TParams};
use crate::layout::Tag;
use crate::native::Outside;
use crate::native::cost;
use crate::native::manifest::Reached;
use crate::native::mir::{
    self, AtomicRmwOp, BasicBlock, BitOp, BlockId, BranchHint, CPass, Callee, CasStrength, Claimed,
    ConvertKind, FnRoles, FnShape, ForeignDecl, Inline, InstanceCount, IrFn, LayoutId, LayoutKey,
    LayoutKind, Layouts, LocalId, Main, MainOut, MirFn, MirParam, MirProgram, MirTy, NumTy,
    Operand, OverflowOp, ParVerdict, Place, PlaceElem, RetShape, RtFn, Rvalue, SaturatingOp, Shape,
    SimdRv, StaticItem, StaticLinkage, Stmt as MirStmt, TagRead, Terminator, VariantField,
    VariantLayout,
};
use crate::prelude::{CpuSet, Feature, Level};
use crate::syntax::RootEffect;
use crate::syntax::{
    AMBIENT, ArithOp, ArrayOp, AtomicOp, AtomicOrd, BinOp, BitsOp, Block, Builtin, BytesOp, CapArg,
    CapArgKind, CapParam, Clause, ConvertOp, Count, EnumDecl, Expr, ExprKind, ExternDecl,
    FieldInit, FileId, FloatOp, FnDecl, FnTy, Frozen, GenOp, Guard, HOME, HandlerDecl, IntTy, Kind,
    Lane, Len, MatchArm, MatchMode, Moved, Mutability, NewInit, Param, Program, RegionCap,
    RegionClass, SlotOp, Span, Stmt, StructDecl, Ty, VariantDecl, WordOp, subst_for,
};

/// The types whose destroy runs nothing in native code: no glue, free or release.
macro_rules! inert_ty {
    () => {
        crate::syntax::scalar_ty!()
            | Ty::Borrow(..)
            | Ty::RRef(..)
            | Ty::Ptr(..)
            | Ty::Slice(..)
            | Ty::Gen(..)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Mem(_)
            | Ty::Atomic(_)
            | Ty::Slots(..)
            | Ty::Fn(..)
            | Ty::Param(_)
    };
}

mod builder;
mod checks;
mod closures;
mod drops;
mod dynbox;
mod exits;
mod handles;
mod hframe;
mod layout;
mod moved;
mod resumptive;
mod storage;
mod suspend;
mod tasks;
mod walk;
use crate::native::passes::frame::{self, FrameSrc, Hop, StepLink, fallible_callee};
use checks::{Conversion, STALE_HANDLE, coerce_int_op, coerce_to, coerce_to_mir};
use closures::{ClosureTemplate, TemplateKey, Visible};
use drops::GlueDecl;
use dynbox::{DynCaps, DynKey};
use exits::{Exit, Leaving, LoopRef, Site};
use hframe::{HField, makes_tasks, submits_device_op, tags_unwinds};
use layout::{
    DropQuery, box_payload, cap_param_regions, collect_region_pairs, is_slice_view, mangle_inst,
    mangle_ty,
};
use moved::{BodyField, FieldAt};
use resumptive::ClauseKinds;
use tasks::{DriveCtx, DriveOut, Groups};

const USIZE: MirTy = MirTy::Fixed(IntTy::Usize);

fn usize_op(n: u64) -> Operand {
    Operand::Fixed(IntTy::Usize, i128::from(n))
}

const HEAP_REG: &str = "heap";
/// How many instances of one function or clause may be lowered one inside another (rustc's
/// `recursion_limit` is 128 too): a recursion that makes a new instance at each call, as one
/// installing a handler around its own call does, has no finite monomorphisation.
const INSTANCE_DEPTH: usize = 128;
/// An `Rc` cell is `RC_HDR` bytes of header (`WeirRcHdr` in rt.c), then the payload.
const RC_HDR: usize = 16;
/// The root ops lowering runs or checks by name (the prelude's `Alloc`, `Free`, `Panic` and
/// `Lock`).
const ALLOC_OP: &str = "alloc";
const FREE_OP: &str = "free";
const RESIZE_OP: &str = "resize";
const PANIC_OP: &str = "panic";
const WITH_LOCK_OP: &str = "with_lock";

type Res<T> = Result<T, Outside>;

/// `sym`, a C symbol the program is to define, is no name the C implementation has: the linker
/// would take the program's for it, in the runtime and in libc itself, with no word (`malloc`).
/// `extern` declarations of such a name are what links C.
fn new_symbol(sym: &str, span: Span) -> Res<()> {
    own_symbol(sym, span)?;
    if !sym.starts_with('_') && !libc_defines(sym) {
        return Ok(());
    }
    let msg = format!(
        "defining `{sym}` for C: the C library has that name, and its own calls and the runtime's would reach the program's; give it another by `link \"…\"`"
    );
    Err(Outside::at(msg, span))
}

/// Whether libc or libm, which the build links, define `sym`: asked of the two in this process,
/// which has libm only where something of its own calls it.
#[cfg(unix)]
fn libc_defines(sym: &str) -> bool {
    use std::ffi::{CString, c_char, c_void};
    unsafe extern "C" {
        fn dlsym(handle: *mut c_void, name: *const c_char) -> *mut c_void;
        #[cfg(target_os = "linux")]
        fn dlopen(name: *const c_char, flags: std::ffi::c_int) -> *mut c_void;
    }
    #[cfg(target_os = "linux")]
    {
        static LIBM: std::sync::Once = std::sync::Once::new();
        // `RTLD_LAZY | RTLD_GLOBAL`: what `RTLD_DEFAULT` searches has it from here on. A libc with
        // no such file has libm's names itself (musl).
        // SAFETY: the name is NUL-terminated, and libm runs nothing when it is loaded.
        LIBM.call_once(|| _ = unsafe { dlopen(c"libm.so.6".as_ptr(), 0x101) });
    }
    // Those glibc links into each program, which its shared library does not list.
    if matches!(sym, "atexit" | "at_quick_exit" | "pthread_atfork") {
        return true;
    }
    let default = if cfg!(target_os = "macos") {
        std::ptr::without_provenance_mut(-2isize as usize)
    } else {
        std::ptr::null_mut()
    };
    // SAFETY: `RTLD_DEFAULT` searches the loaded libraries for a NUL-terminated name.
    CString::new(sym).is_ok_and(|s| !unsafe { dlsym(default, s.as_ptr()) }.is_null())
}

#[cfg(not(unix))]
fn libc_defines(_: &str) -> bool {
    false
}

/// `sym`, a C symbol the program names, is none of the runtime's, which the build links beside
/// it: no verdict, since what a program is linked with is its build's (W-Link clause 3).
fn own_symbol(sym: &str, span: Span) -> Res<()> {
    if !sym.starts_with("weir_") {
        return Ok(());
    }
    let msg = format!(
        "`link \"{sym}\"`: `weir_…` are the symbols of the runtime `weir build` links into every program"
    );
    Err(Outside::at(msg, span))
}

fn outside(what: impl std::fmt::Display, span: Span) -> Outside {
    Outside::at(what.to_string(), span)
}

/// How `main`'s value of type `ty` prints when it needs no layout of its own: a scalar, a
/// `Str`, the prelude's `ExitCode`, or the label the interpreter shows for an opaque value;
/// `None` for an enum, an array or a type native code does not lower as a result.
fn shown_as(idx: &Index<'_>, ty: &Ty) -> Option<MainOut> {
    Some(match ty {
        Ty::Unit => MainOut::Unit,
        Ty::Int => MainOut::Int,
        Ty::Fixed(it) => MainOut::Fixed(*it),
        Ty::Float(ft) => MainOut::Float(*ft),
        Ty::Bool => MainOut::Bool,
        Ty::Char => MainOut::Char,
        Ty::Str => MainOut::Str,
        // The prelude's `ExitCode` ends the run `exit <code>` (W-Root clause 4).
        Ty::Named(n, _, _) if n == "ExitCode" => MainOut::Exit,
        Ty::Named(n, _, _) if idx.enum_decl(n).is_none() => {
            MainOut::Tag(format!("{} {{ .. }}", n.as_str()))
        }
        Ty::Borrow(..) | Ty::RRef(..) => MainOut::Tag("<ref>".into()),
        Ty::Ptr(..) => MainOut::Tag("<ptr>".into()),
        Ty::Fn(..) => MainOut::Tag("<closure>".into()),
        Ty::Owner(..) => MainOut::Tag("<region>".into()),
        Ty::Rc(Count::Plain, ..) => MainOut::Tag("<rc>".into()),
        Ty::Rc(Count::Atomic, ..) => MainOut::Tag("<arc>".into()),
        Ty::Gen(..) => MainOut::Tag("<gen>".into()),
        Ty::Atomic(_) => MainOut::Tag("<atomic>".into()),
        Ty::Mutex(_) => MainOut::Tag("<mutex>".into()),
        Ty::Boxed(_, inner) => match &**inner {
            Ty::Named(n, _, _) => MainOut::Tag(format!("{} {{ .. }}", n.as_str())),
            _ => MainOut::Tag("<box>".into()),
        },
        _ => return None,
    })
}

/// An effect's identity: its declaration at its arguments, defaults filled and regions stripped.
/// A root effect at the arguments the root serves (its defaults) is the root's.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum EffectKey {
    Root(RootEffect),
    Decl(String, Vec<Ty>),
}

impl EffectKey {
    fn of(idx: &Index<'_>, name: &str, args: &[Ty]) -> EffectKey {
        let Some(e) = idx.effect_decl(name) else {
            return EffectKey::Decl(name.to_string(), args.to_vec());
        };
        let mut full = args.to_vec();
        crate::syntax::fill_type_defaults(&e.tparams, &mut full);
        let full: Vec<Ty> = full.iter().map(Ty::erase_regions).collect();
        if let Some(root) = RootEffect::from_name(name) {
            let mut served = Vec::new();
            crate::syntax::fill_type_defaults(&e.tparams, &mut served);
            if full == served {
                return EffectKey::Root(root);
            }
        }
        EffectKey::Decl(name.to_string(), full)
    }

    /// The effect of capability parameter `cp`, under the type substitution `sub`.
    fn param(idx: &Index<'_>, cp: &crate::syntax::CapParam, sub: &[(String, Ty)]) -> EffectKey {
        let args: Vec<Ty> = (cp.effect_args.iter())
            .map(|(t, _)| t.subst_ty(sub))
            .collect();
        EffectKey::of(idx, &cp.effect, &args)
    }

    fn name(&self) -> &str {
        match self {
            EffectKey::Root(e) => e.name(),
            EffectKey::Decl(n, _) => n,
        }
    }

    /// Its written arguments: none for the root's (its defaults).
    fn args(&self) -> &[Ty] {
        match self {
            EffectKey::Root(_) => &[],
            EffectKey::Decl(_, args) => args,
        }
    }

    /// Whether a capability of this effect is one of `want`'s, as the checker resolves a glue
    /// or canonical consumer parameter (`CapSig::instance_of`): the same, or one whose effect
    /// includes `want`'s at the same arguments (`effect A : P`, `Alloc : Free`; W-Cap clause 7).
    fn is_one_of(&self, idx: &Index<'_>, want: &EffectKey) -> bool {
        self == want || self.args() == want.args() && idx.includes(self.name(), want.name())
    }
}

impl std::fmt::Display for EffectKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&crate::syntax::fmt_effect(self.name(), self.args()))
    }
}

/// A slot of the capability pack a tracked release or `Rc` glue passes its glue:
/// the capability of an effect the stored types' glue performs, with the region a `drop`
/// block's capability names it to serve, or the `Free` of a region other than the one the value
/// is stored in.
#[derive(Clone, Debug, PartialEq, Eq)]
enum GlueSlot {
    Effect(EffectKey, Option<String>),
    Free(String),
}

/// Static identity of a handler or region capability.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum CapId {
    /// The root's handler, or a capability parameter of a root effect of a closure's function
    /// that only calls supplying the root's handler reach (`build_closure_fn`).
    Root(RootEffect),
    /// A closure's capability parameter of a declared effect no root handler serves: performing
    /// on it leaves the slice.
    Opaque(EffectKey),
    ArenaAlloc(String),
    /// A pool owner's `alloc` (its operand the pool): each block a node of the pool, which its
    /// release gives back.
    PoolAlloc(String),
    ArenaFree(String),
    User(Inst),
}

/// A user handler instance as code sees it: the handler, its type arguments in the installer's
/// regions, what it was supplied, its answer type, the region its capability carries and the
/// effect arguments it was installed at. Installations share it; an abort finds its `with` by
/// frame pointer.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct HandlerInst {
    handler: String,
    /// Not erased: its clauses destroy values of these types, and a glue they instantiate binds
    /// no `_` of the clause's, so each box's region is the one the installation wrote.
    targs: Vec<Ty>,
    /// The installer's regions `targs` names that their owner frees (`CallSpec::arena_regs`).
    arena_regs: Vec<String>,
    effect: EffectKey,
    caps: Vec<CapId>,
    /// Which of its handler's `state_pools` the installation holds a pool of, whose address its
    /// frame has.
    pools: Vec<usize>,
    ans: Option<MirTy>,
    /// An allocator's served region; else the instance's `_` where its effect's op signatures
    /// name it (R-Home clause 14): the region a perform reads their `_` as.
    region: Option<String>,
    /// The handled effect's arguments with the regions the installation fixed (R-Home clauses
    /// 4, 14): what a perform reads its op signature through.
    args: Vec<Ty>,
    /// A suspending handler's installation: its `with` body function, which every resume of its
    /// continuations steps (design §10.2: no dynamic S-dispatch).
    site: Option<String>,
    /// The suspending capabilities of `caps` supplied inside a `shield` (their index): its
    /// clauses and `finally` run at the `with`, inside that `shield` (`bind_frame_caps`).
    shielded: Vec<usize>,
    /// Its clause runs in a drive a `shield` encloses, so each of its own drives is one too:
    /// what its clause is an instance of there, never a capability's (`LowerCtx::in_shield`).
    in_shield: bool,
    /// Its clause answers a perform a `shield` encloses (`LowerCtx::covered`), so what it suspends
    /// on is inside that `shield` too until it drives the performer on: a cancel there would
    /// cancel the performer with it. Of its clause alone, as `in_shield`.
    covered: bool,
    /// The CPU features its installation proved beyond its handler's own (`Feature::bit`s): the
    /// level of a `Widest` arm, which makes each arm its own instance; else none.
    isa: u8,
}

/// `caps` as an error names them, `[a, b]`, each `depth` levels deep (`CapId::sketch`).
fn sketch_caps(caps: &[CapId], depth: usize, out: &mut String) {
    if caps.is_empty() {
        return;
    }
    if depth == 0 {
        out.push_str("[…]");
        return;
    }
    out.push('[');
    for (i, c) in caps.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        c.sketch(depth - 1, out);
    }
    out.push(']');
}

/// An instance of item `name` as an error names it: `name<targs>[caps]`, its capabilities
/// `depth` levels deep.
fn sketch_inst(name: &str, targs: &[Ty], caps: &[CapId], depth: usize, out: &mut String) {
    out.push_str(name);
    if !targs.is_empty() {
        let targs: Vec<String> = targs.iter().map(Ty::to_string).collect();
        _ = write!(out, "<{}>", targs.join(", "));
    }
    sketch_caps(caps, depth, out);
}

impl HandlerInst {
    fn sketch(&self, depth: usize, out: &mut String) {
        sketch_inst(&self.handler, &self.targs, &self.caps, depth, out);
    }
}

impl UnitKey {
    /// The item a unit is an instance of, by its Core W name, and the type arguments it is
    /// instantiated at, as `instance_counts` counts them; `None` for a unit it does not count.
    fn counted(&self) -> Option<(String, &[Ty])> {
        Some(match self {
            UnitKey::Fn { name, targs, .. } => (name.clone(), &targs[..]),
            UnitKey::Clause { inst, op, .. } => (format!("{}.{op}", inst.handler), &inst.targs[..]),
            UnitKey::Finally { inst, .. } => (format!("{} finally", inst.handler), &inst.targs[..]),
            UnitKey::Backing { inst } => (format!("{} backing", inst.handler), &inst.targs[..]),
            UnitKey::Glue { name, targs, .. } => (format!("drop {name}"), &targs[..]),
            UnitKey::Extern { .. } | UnitKey::PoolDrop { .. } | UnitKey::GlueDispatch { .. } => {
                return None;
            }
        })
    }
}

/// A user handler instance, hash-consed (`LowerCtx::intern`): one per distinct `HandlerInst`,
/// numbered in the order lowering first made it. An instance's capabilities name the instances
/// below it, so a chain of `n` nested installations has instances of size `1…n`; interned,
/// each is a number and a pointer to its own fields, and cloning, hashing and comparing one for
/// equality is constant time, not a walk of the chain (NativeFollow 6003). Ordered by contents,
/// as the `HandlerInst` it stands for.
#[derive(Clone)]
struct Inst(Rc<(usize, HandlerInst)>);

impl std::ops::Deref for Inst {
    type Target = HandlerInst;
    fn deref(&self) -> &HandlerInst {
        &self.0.1
    }
}

impl PartialEq for Inst {
    fn eq(&self, other: &Inst) -> bool {
        self.0.0 == other.0.0
    }
}

impl Eq for Inst {}

impl Hash for Inst {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.0.hash(state);
    }
}

impl Ord for Inst {
    fn cmp(&self, other: &Inst) -> std::cmp::Ordering {
        if self == other {
            std::cmp::Ordering::Equal
        } else {
            (**self).cmp(&**other)
        }
    }
}

impl PartialOrd for Inst {
    fn partial_cmp(&self, other: &Inst) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl std::fmt::Debug for Inst {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        (**self).fmt(f)
    }
}

impl CapId {
    /// A closure's capability parameter of effect `key`.
    fn param(key: EffectKey) -> CapId {
        match key {
            EffectKey::Root(e) => CapId::Root(e),
            key @ EffectKey::Decl(..) => CapId::Opaque(key),
        }
    }

    /// The effect it serves.
    fn effect(&self) -> std::borrow::Cow<'_, EffectKey> {
        use std::borrow::Cow;
        match self {
            CapId::Root(e) => Cow::Owned(EffectKey::Root(*e)),
            CapId::Opaque(key) => Cow::Borrowed(key),
            CapId::ArenaAlloc(_) | CapId::PoolAlloc(_) => {
                Cow::Owned(EffectKey::Root(RootEffect::Alloc))
            }
            CapId::ArenaFree(_) => Cow::Owned(EffectKey::Root(RootEffect::Free)),
            CapId::User(inst) => Cow::Borrowed(&inst.effect),
        }
    }

    /// Whether it reclaims storage (`Free`).
    fn frees(&self) -> bool {
        *self.effect() == EffectKey::Root(RootEffect::Free)
    }

    /// Whether it serves a required `Free` (`Alloc : Free`): a `Free`, or any `Alloc` (the
    /// root's, an arena's or a user handler's), which frees what it allocated.
    fn serves_free(&self) -> bool {
        self.frees() || *self.effect() == EffectKey::Root(RootEffect::Alloc)
    }

    fn region(&self) -> Option<String> {
        match self {
            CapId::Root(RootEffect::Alloc | RootEffect::Free) => Some(HEAP_REG.into()),
            CapId::ArenaAlloc(r) | CapId::PoolAlloc(r) | CapId::ArenaFree(r) => Some(r.clone()),
            CapId::User(inst) => inst.region.clone(),
            CapId::Root(_) | CapId::Opaque(_) => None,
        }
    }

    fn is_arena(&self) -> bool {
        match self {
            CapId::ArenaAlloc(_) | CapId::ArenaFree(_) => true,
            CapId::User(inst) => inst.caps.iter().any(CapId::is_arena),
            CapId::Root(_) | CapId::Opaque(_) | CapId::PoolAlloc(_) => false,
        }
    }

    /// It as an error names it, a user handler's capabilities `depth` levels deep: `Fwd[Fwd[…]]`.
    fn sketch(&self, depth: usize, out: &mut String) {
        match self {
            CapId::User(inst) => inst.sketch(depth, out),
            CapId::ArenaAlloc(r) | CapId::PoolAlloc(r) | CapId::ArenaFree(r) => {
                _ = write!(out, "{}@{r}", self.effect());
            }
            _ => _ = write!(out, "{}", self.effect()),
        }
    }

    /// Whether it is, or reaches through a user handler's capabilities, an arena's or pool's
    /// capability for `region`: then `region` is that owner's, which frees its storage.
    fn owner_cap_of(&self, region: &str) -> bool {
        match self {
            CapId::ArenaAlloc(r) | CapId::ArenaFree(r) | CapId::PoolAlloc(r) => r == region,
            CapId::User(inst) => inst.caps.iter().any(|c| c.owner_cap_of(region)),
            CapId::Root(_) | CapId::Opaque(_) => false,
        }
    }
}

impl LowerCtx<'_, '_> {
    /// Whether an op performed through capability `cap` may suspend the performing code.
    fn cap_suspends(&self, cap: &CapId) -> bool {
        match cap {
            CapId::User(inst) => {
                self.idx
                    .handler(&inst.handler)
                    .is_some_and(|h| self.kinds.suspends(h))
                    || inst.caps.iter().any(|c| self.cap_suspends(c))
            }
            _ => false,
        }
    }
}

/// What a call supplies a function instance besides its type arguments and capabilities.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct CallSpec {
    /// The caller's region for each of the callee's region names (and region-owner parameters).
    reg_args: Vec<(String, String)>,
    /// The caller's pools the callee reaches, passed after its capabilities.
    pool_regs: Vec<String>,
    /// The caller's arena regions its type arguments name: a `free` there is the arena's, a
    /// no-op (a `Buf<T>[a]` the callee destroys; `lookup_free_cap`).
    arena_regs: Vec<String>,
    /// Suspending capability parameters supplied inside a `shield` (their index).
    shielded: Vec<usize>,
    /// Callback parameters specialised to the closure literal passed (index, function, and the
    /// suspending captures a `shield` covers where it is passed: `ClosureInfo::shielded`).
    closures: Vec<(usize, String, Vec<usize>)>,
}

/// What a call of a function passes it, evaluated (`FnBuilder::call_fn`).
#[derive(Default)]
struct Given {
    caps: Vec<(CapId, Operand)>,
    /// `CallSpec::shielded`.
    shielded: Vec<usize>,
    /// Each argument, its type, and the region it owns or borrows the owner of.
    args: Vec<(Operand, Ty, Option<String>)>,
    /// `CallSpec::closures`.
    closures: Vec<(usize, String, Vec<usize>)>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum UnitKey {
    Fn {
        name: String,
        targs: Vec<Ty>,
        caps: Vec<CapId>,
        spec: CallSpec,
    },
    Clause {
        inst: Inst,
        op: String,
        closures: Vec<(usize, String, Vec<usize>)>,
    },
    Finally {
        inst: Inst,
    },
    /// A struct's or enum's drop glue: its `drop` block's capabilities (a struct's), the ones
    /// its fields' glue performs, the `Free` of each other region it frees in, the `Free[r]` its
    /// fields' glue takes, and whether it is passed the pool owning its home.
    Glue {
        name: String,
        targs: Vec<Ty>,
        home: Option<String>,
        caps: Vec<CapId>,
        extra_caps: Vec<CapId>,
        free_caps: BTreeMap<String, CapId>,
        glue_frees: BTreeMap<String, CapId>,
        home_pool: bool,
    },
    Extern {
        name: String,
    },
    PoolDrop {
        ty: Ty,
        reg: String,
        /// `reg`'s owner frees it.
        owned: bool,
        /// Each capability the glue binds and its pack slot.
        slots: Vec<(CapId, usize)>,
        pack_len: usize,
    },
    /// A user `Alloc` instance as a region owner's backing: `fn(env, p, size, align)` calls its
    /// `alloc` (`p` null) or `free` clause with its frame as `env` (rt.c's `WeirBacking`).
    Backing {
        inst: Inst,
    },
    /// A destroy site's glue dispatcher: each glue kind and the glue it runs.
    GlueDispatch {
        arms: Vec<(i64, String)>,
    },
}

/// Where a program is entered. Its exports are entered beside either.
#[derive(Clone, Copy, Debug)]
pub enum Root<'a> {
    /// The binary runs this function as `main`: `main`, or a `#[test]` (`weir test --native`).
    Fn(&'a str),
    /// A library: C calls its exports and nothing else, a `main` in it is not compiled.
    Exports,
}

/// Lowers the accepted program `idx` (`Analysis::accepted`), whose source map is `sources`, from
/// `root`.
///
/// With `cost` it notes what each unit costs, which it returns beside the program for the cost
/// report (`cost::report`).
pub fn lower<'a>(
    idx: &'a Index<'_>,
    sources: &'a SourceMap,
    root: Root<'_>,
    cost: bool,
) -> Res<(MirProgram, Option<cost::Lowered>)> {
    let groups = Groups::of(idx);
    let reads = written_reads(idx.program());
    let mut cx = LowerCtx {
        idx,
        sources,
        layouts: Layouts::new(groups.word),
        named: HashMap::new(),
        fns: Vec::new(),
        instances: HashMap::new(),
        releases: HashMap::new(),
        next_id: 0,
        next_region: 0,
        tracked_regs: HashMap::new(),
        glue_kinds: Vec::new(),
        closure_templates: Vec::new(),
        template_keys: HashMap::new(),
        template_scopes: HashMap::new(),
        closure_insts: HashMap::new(),
        closure_sources: HashMap::new(),
        closure_lits: HashMap::new(),
        rooted_closures: HashMap::new(),
        indirect_caps: HashSet::new(),
        lowering: Vec::new(),
        lowering_epoch: 0,
        unit_depth: HashMap::new(),
        insts: RefCell::default(),
        pool_backings: HashMap::new(),
        roles: HashMap::new(),
        fn_index: HashMap::new(),
        step_waits: StepWaits::default(),
        drives: HashMap::new(),
        drive_reads: RefCell::default(),
        frame_srcs: HashMap::new(),
        kinds: ClauseKinds::of(idx),
        groups,
        task_fns: HashMap::new(),
        task_starts: HashMap::new(),
        closure_envs: HashMap::new(),
        foreign_entries: HashMap::new(),
        shared_frames: HashSet::new(),
        hframes: HashMap::new(),
        pars: Vec::new(),
        foreign: Vec::new(),
        statics: Vec::new(),
        drop_memo: RefCell::default(),
        by_name: RefCell::default(),
        variant_at: RefCell::default(),
        copied: reads.copied,
        refilled: reads.refilled,
        shielded_drives: shielded_drives(idx.program()),
        writes_shield: tasks::program_has(idx, |e| matches!(e.kind, ExprKind::Shield(_))),
        dyn_tables: dynbox::DynTables::default(),
        with_names: HashMap::new(),
        with_jumps: HashMap::new(),
        authority: Default::default(),
        origins: Vec::new(),
        cost: cost.then(CostNotes::default),
    };
    let main = match root {
        Root::Fn(name) => Some(cx.main(name)?),
        Root::Exports => None,
    };
    for f in &idx.program().fns {
        if let Some(sym) = &f.export {
            cx.export(f, sym)?;
        }
    }
    // Storage with a C name is C's to reach whether or not the program does.
    for x in &idx.program().externs {
        if (x.as_static()).is_some_and(|(s, _)| !s.external && s.sym.is_some()) {
            cx.instantiate_extern(x)?;
        }
    }
    cx.build_dyn()?;
    let mut fns = std::mem::take(&mut cx.fns);
    bytes_args_in_locals(&mut fns);
    for f in &mut fns {
        f.roles = cx.roles_of(&f.name);
    }
    // A closure's function under the root's handlers reaches no indirect call supplying what
    // it does not run as: indirect calls of its type (types are monomorphic), its signature
    // and its capabilities' effects, since every capability passes as a `Ptr`.
    for (&t, (func, bound)) in &cx.rooted_closures {
        let Some(f) =
            (cx.fn_index.get(func).map(|&i| &fns[i])).filter(|f| f.roles.has(FnRoles::ESCAPED))
        else {
            continue;
        };
        let params = (f.params[1..].iter())
            .map(|p| f.locals[p.local.0 as usize])
            .collect::<Vec<_>>();
        let ClosureTemplate { site, shape, .. } = &cx.closure_templates[t];
        let effects = closures::effect_names(cx.idx, shape.clos_caps, &site.ty_subst);
        if (cx.indirect_caps.iter()).any(|((args, ret), names, caps)| {
            *args == params
                && *ret == f.ret
                && *names == effects
                && !closures::runs_as_supplied(bound, caps)
        }) {
            return Err(
                "an indirect call supplying a closure's capability another handler"
                    .to_string()
                    .into(),
            );
        }
    }
    let srcs = std::mem::take(&mut cx.frame_srcs);
    let run = main.as_ref().map(|(run, _)| run.sym.as_str());
    let layout = frame::lay_out_frames(&mut fns, &srcs, &mut cx.layouts, run);
    if let (Some(path), Some((run, _))) = (layout?, &main) {
        return Err(cx.entry_suspends(run.decl, &path));
    }
    let main = main.map(|(_, main)| main);
    let entry = main.as_ref().map(|m| m.entry.as_str());
    crate::native::passes::unwind::narrow(&mut fns, entry);
    crate::native::passes::tails::share(&mut fns);
    cx.fns = fns;
    let instances = instance_counts(cx.instances.keys());
    let reached = reached_items(cx.instances.keys());
    let cost = (cx.cost.take()).map(|notes| cx.cost_lowered(notes));

    let prog = MirProgram {
        layouts: cx.layouts,
        fns: cx.fns,
        main,
        pars: cx.pars,
        foreign: cx.foreign,
        statics: cx.statics,
        instances,
        reached,
        authority: cx.authority,
        origins: cx.origins,
    };
    Ok((prog, cost))
}

/// The function the binary runs, and its instance.
struct Run<'p> {
    decl: &'p FnDecl,
    sym: String,
}

impl<'p> LowerCtx<'_, 'p> {
    /// Instantiates the program's root function `name` with the root's capabilities, and what C
    /// `main` calls and prints of it.
    fn main(&mut self, name: &str) -> Res<(Run<'p>, Main)> {
        let idx = self.idx;
        let main_decl = idx
            .fn_decl(name)
            .ok_or_else(|| format!("the program has no `{name}`"))?;
        if !main_decl.tparams.is_empty() {
            return Err(outside(format_args!("generic `{name}`"), main_decl.span));
        }
        let mut caps = Vec::new();
        let mut throw_idx = None;
        let mut exit_idx = None;
        // Root `Reactor`/`Threads` tokens lower like any root capability; performing one of their
        // ops is what leaves the slice. A foreign effect is its `link` handler, which the root
        // installs around `main` (`root_entry`).
        let mut foreign = false;
        for (i, cp) in main_decl.caps.iter().enumerate() {
            let Some(eff) = RootEffect::from_name(&cp.effect) else {
                caps.push(self.root_linked(cp)?);
                foreign = true;
                continue;
            };
            if eff == RootEffect::Throw {
                throw_idx = Some(i);
            }
            if eff == RootEffect::Exit {
                exit_idx = Some(i);
            }
            caps.push(CapId::Root(eff));
        }
        let ret = self.mir_ty(&main_decl.ret, main_decl.ret_span)?;
        let out = match &main_decl.ret {
            Ty::Named(n, _, args) if idx.enum_decl(n).is_some() => {
                let en = idx.enum_decl(n).expect("an enum");
                let id = self.ensure_enum_layout(en, args)?;
                let row = &self.layouts[id];
                let vars = (en.variants.iter())
                    .zip(row.variants())
                    .map(|(v, l)| {
                        let label = if v.fields.is_empty() {
                            v.name.clone()
                        } else {
                            format!("{}(..)", v.name)
                        };
                        (row.tag_case(l), label)
                    })
                    .collect();
                MainOut::Enum(vars)
            }
            Ty::Never => MainOut::Unit,
            // Each element as `main` returning one shows it (R-Array): the interpreter's `show`,
            // an array of arrays level by level.
            Ty::Array(..) => {
                let (mut dims, mut t) = (Vec::new(), &main_decl.ret);
                while let Ty::Array(n, e) = t {
                    dims.push((n.value().expect("a checked array length"), idx.layout(e).0));
                    t = e;
                }
                let elem = match shown_as(idx, t) {
                    // An element is a struct, not the run's exit code.
                    Some(MainOut::Exit) => MainOut::Tag("ExitCode { .. }".into()),
                    Some(out) => out,
                    None => {
                        return Err(outside(
                            format_args!(
                                "`main` returning `{}`: an array's value prints only for elements of a scalar, `Str` or opaque type, not `{t}`",
                                main_decl.ret
                            ),
                            main_decl.ret_span,
                        ));
                    }
                };
                MainOut::Array {
                    dims,
                    elem: Box::new(elem),
                }
            }
            other => shown_as(idx, other)
                .ok_or_else(|| outside(format_args!("`{other}` type"), main_decl.ret_span))?,
        };

        // `main`'s ambient region is `heap`.
        let spec = CallSpec {
            reg_args: vec![(AMBIENT.to_string(), HEAP_REG.to_string())],
            ..CallSpec::default()
        };
        let sym = self.instantiate_fn(main_decl, &[], &caps, spec)?;
        let entry = if foreign {
            self.root_entry(main_decl, &sym, &caps, ret, None)?
        } else {
            sym.clone()
        };
        let main = Main {
            entry,
            ret,
            out,
            cap_count: caps.len(),
            throw_idx,
            exit_idx,
        };
        let run = Run {
            decl: main_decl,
            sym,
        };
        Ok((run, main))
    }
}

impl LowerCtx<'_, '_> {
    /// The refusal of `main` (`decl`) as a step function, from the way `path` from it to what
    /// makes it one (`frame::lay_out_frames`): what it would suspend at and what to write
    /// instead, then each function on the way with the place in a file of the program where it
    /// calls the next one or suspends, innermost first down to `main` (decision 10096). From
    /// `main` nothing suspends but what the lowering cannot rule out: a `with` passing a
    /// suspension of its body on because a closure value in scope may suspend (decision 10098).
    fn entry_suspends(&self, decl: &FnDecl, path: &[StepLink]) -> Outside {
        let name = &decl.name;
        let mut out = Outside::from(format!(
            "`{name}` would suspend where a `with` passes on a suspension of its body, and nothing \
             resumes it: a closure value its body names that may suspend (one calling a \
             recursion still being compiled may) makes it pass one on; call the closure outside \
             the `with`'s body"
        ));
        for link in path.iter().rev().filter(|l| !l.func.starts_with("weir.")) {
            if let Some(at) = link.at.filter(|s| matches!(s.file, FileId::User(_))) {
                out = out.within(self.unit_name(&link.func), at);
            }
        }
        out
    }

    /// An instance as the cost report names it: `name<targs>[caps]`, with the program's names
    /// for items and handlers, capabilities `depth` levels deep and an owner's by its class
    /// (`Alloc@arena`), not by its region's minted name.
    fn shown_inst(&self, name: &str, targs: &[Ty], caps: &[CapId], depth: usize, out: &mut String) {
        out.push_str(self.shown(name));
        if !targs.is_empty() {
            let targs: Vec<String> = targs.iter().map(Ty::to_string).collect();
            _ = write!(out, "<{}>", targs.join(", "));
        }
        if caps.is_empty() {
            return;
        }
        if depth == 0 {
            out.push_str("[…]");
            return;
        }
        out.push('[');
        for (i, c) in caps.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            match c {
                CapId::User(inst) => {
                    self.shown_inst(&inst.handler, &inst.targs, &inst.caps, depth - 1, out);
                }
                CapId::ArenaAlloc(_) | CapId::ArenaFree(_) => {
                    _ = write!(out, "{}@arena", c.effect())
                }
                CapId::PoolAlloc(_) => _ = write!(out, "{}@pool", c.effect()),
                CapId::Root(_) | CapId::Opaque(_) => _ = write!(out, "{}", c.effect()),
            }
        }
        out.push(']');
    }

    /// The allocator `cid` is, as the cost report names one.
    fn allocator(&self, cid: &CapId) -> String {
        match cid {
            CapId::Root(_) => "the root heap".into(),
            CapId::ArenaAlloc(_) | CapId::ArenaFree(_) => "an arena".into(),
            CapId::PoolAlloc(_) => "a pool".into(),
            CapId::User(inst) => {
                let mut s = String::new();
                self.shown_inst(&inst.handler, &inst.targs, &inst.caps, 3, &mut s);
                format!("handler `{s}`")
            }
            CapId::Opaque(key) => format!("`{key}`"),
        }
    }

    /// Each unit made for an item of the program (`instances`), described for the cost
    /// report: its item, kind, specialisation and declaration. A clause says the kind it is
    /// written at and the one it is lowered at: run in place where its op is performed
    /// (`tail`, `fallible`, `terminal`, a tail-resumptive `linear` or `once`, `ClauseKinds`) or
    /// by its handler's drive.
    fn cost_units(&self) -> HashMap<String, cost::Unit> {
        let at: HashMap<&str, Span> = (self.origins.iter())
            .map(|o| (o.sym.as_str(), o.at))
            .collect();
        let spec = |name: &str, targs: &[Ty], caps: &[CapId]| {
            let mut s = String::new();
            self.shown_inst(name, targs, caps, 3, &mut s);
            s
        };
        let literals = |n: usize| match n {
            0 => String::new(),
            1 => ", specialised to 1 closure literal".into(),
            n => format!(", specialised to {n} closure literals"),
        };
        let mut out = HashMap::new();
        for (key, sym) in &self.instances {
            let (item, kind, spec) = match key {
                UnitKey::Fn {
                    name,
                    targs,
                    caps,
                    spec: s,
                } => {
                    let shown = self.shown(name);
                    let sp = spec(shown, targs, caps) + &literals(s.closures.len());
                    (shown.to_string(), "fn".to_string(), sp)
                }
                UnitKey::Clause { inst, op, closures } => {
                    let handler = self.shown(&inst.handler);
                    let cl = (self.idx.handler(&inst.handler)).and_then(|h| self.clause_of(h, op));
                    let kind = match cl {
                        Some(cl) => {
                            let lowered = self.kinds.kind(cl);
                            let runs = match lowered.suspends() {
                                true => "run by its drive",
                                false => "run in place",
                            };
                            match lowered == cl.kind {
                                true => format!("clause `{}`, {runs}", cl.kind),
                                false => {
                                    format!("clause `{}` lowered as `{lowered}`, {runs}", cl.kind)
                                }
                            }
                        }
                        None => "clause".into(),
                    };
                    let sp = spec(handler, &inst.targs, &inst.caps) + &literals(closures.len());
                    (format!("{handler}.{op}"), kind, sp)
                }
                UnitKey::Finally { inst } => {
                    let handler = self.shown(&inst.handler);
                    let sp = spec(handler, &inst.targs, &inst.caps);
                    (format!("{handler} finally"), "finally".into(), sp)
                }
                UnitKey::Backing { inst } => {
                    let handler = self.shown(&inst.handler);
                    let sp = spec(handler, &inst.targs, &inst.caps);
                    (format!("{handler} backing"), "backing".into(), sp)
                }
                UnitKey::Glue {
                    name, targs, caps, ..
                } => {
                    let shown = self.shown(name);
                    let sp = spec(shown, targs, caps);
                    (format!("drop {shown}"), "glue".into(), sp)
                }
                UnitKey::Extern { name } => {
                    (self.shown(name).to_string(), "extern".into(), String::new())
                }
                UnitKey::PoolDrop { ty, .. } => {
                    (format!("pool drop {ty}"), "glue".into(), String::new())
                }
                UnitKey::GlueDispatch { .. } => continue,
            };
            let unit = cost::Unit {
                item,
                counted: key.counted().map(|(core, _)| core),
                kind,
                spec,
                at: at.get(sym.as_str()).copied(),
            };
            out.insert(sym.clone(), unit);
        }
        out
    }

    /// What the cost report reads of lowering: the notes, each suspending perform's naming the
    /// clause instance its handler's drive runs for it (made with no closure literals,
    /// `instantiate_clause`), or none where lowering made none, and the units.
    fn cost_lowered(&self, c: CostNotes) -> cost::Lowered {
        let CostNotes {
            mut notes,
            performs,
        } = c;
        for (sym, i, inst, op) in performs {
            let key = UnitKey::Clause {
                inst,
                op,
                closures: Vec::new(),
            };
            if let Some(cost::Note::Perform { clause, .. }) =
                notes.get_mut(&sym).and_then(|n| n.get_mut(i))
            {
                *clause = self.instances.get(&key).cloned();
            }
        }
        cost::Lowered {
            notes,
            units: self.cost_units(),
        }
    }

    /// An item's name as its program writes it: a surface path for an elaborated item.
    fn shown<'n>(&'n self, core: &'n str) -> &'n str {
        self.sources.surface_name(core).unwrap_or(core)
    }

    /// How a refusal names the function or clause instance `sym`; one the lowering made for no
    /// item of the program is a `with` body's (`lower_with`) or else a closure's.
    fn unit_name(&self, sym: &str) -> String {
        match self
            .instances
            .iter()
            .find(|(_, s)| *s == sym)
            .map(|(k, _)| k)
        {
            Some(UnitKey::Fn { name, .. }) => format!("`{name}`"),
            Some(UnitKey::Clause { inst, op, .. }) => format!("`{}.{op}`", inst.handler),
            _ if sym.starts_with("w.with_body_") => "a `with` body".into(),
            _ => "a closure".into(),
        }
    }
}

/// The bits of feature `f` and of the features it includes (`Avx2` brings `Sse42`), as
/// `WEIR_CPU` names them (`CpuSet::parse`).
fn feature_bits(f: Feature) -> u8 {
    let set = CpuSet::parse(f.op()).expect("a feature's op names it in `WEIR_CPU`");
    (Feature::ALL.into_iter())
        .filter(|&g| set.has(g))
        .fold(0, |acc, g| acc | g.bit())
}

/// The bits of every feature a CPU at `level` has (`feature_bits`).
fn level_bits(level: Level) -> u8 {
    (level.features().iter()).fold(0, |acc, &f| acc | feature_bits(f))
}

/// Every `Bytes[n]` call argument that is not a whole local is first moved into one: a `Bytes`
/// parameter is `byval` at `llvm.rs`'s `BYTES_ALIGN`, which the caller's source must have too,
/// and a whole `Bytes` local has it wherever it is stored (decision 3872).
fn bytes_args_in_locals(fns: &mut [MirFn]) {
    for f in fns.iter_mut() {
        for bi in 0..f.blocks.len() {
            let mut si = 0;
            while si < f.blocks[bi].stmts.len() {
                let MirStmt::Call { args, .. } = &mut f.blocks[bi].stmts[si] else {
                    si += 1;
                    continue;
                };
                let mut moves = Vec::new();
                for a in args.iter_mut() {
                    let Operand::Place(p) = a else { continue };
                    if !matches!(p.ty, MirTy::Bytes(_)) || p.proj.is_empty() {
                        continue;
                    }
                    let l = LocalId(u32::try_from(f.locals.len()).expect("local count"));
                    f.locals.push(p.ty);
                    let at = Place::local(l, p.ty);
                    let from = std::mem::replace(a, Operand::Place(at.clone()));
                    moves.push(MirStmt::Assign(at, Rvalue::Use(from)));
                }
                let n = moves.len();
                f.blocks[bi].stmts.splice(si..si, moves);
                si += n + 1;
            }
        }
    }
}

/// The source items the lowered units instantiate, by name: what `weir build --manifest` reads
/// as reached from `main` (its trusted code, systems.md §26.7).
fn reached_items<'k>(keys: impl Iterator<Item = &'k UnitKey>) -> Reached {
    let mut r = Reached::default();
    for k in keys {
        let (set, name) = match k {
            UnitKey::Fn { name, .. } => (&mut r.fns, name),
            UnitKey::Clause { inst, .. }
            | UnitKey::Finally { inst, .. }
            | UnitKey::Backing { inst } => (&mut r.handlers, &inst.handler),
            UnitKey::Glue { name, .. } => (&mut r.types, name),
            UnitKey::Extern { name } => (&mut r.externs, name),
            UnitKey::PoolDrop { .. } | UnitKey::GlueDispatch { .. } => continue,
        };
        set.insert(name.clone());
    }
    r
}

/// Native instances per source item, most first (then by name): a `fn` per type arguments,
/// capabilities and specialised closure arguments, a clause or `finally` per handler instance,
/// a handler instance's backing trampoline (`{handler} backing`, its `alloc` and `free` clauses
/// as an owner's backing), a type's drop glue per instantiation.
fn instance_counts<'k>(keys: impl Iterator<Item = &'k UnitKey>) -> Vec<InstanceCount> {
    let mut counts: BTreeMap<String, HashMap<&'k [Ty], usize>> = BTreeMap::new();
    for (item, targs) in keys.filter_map(UnitKey::counted) {
        *counts.entry(item).or_default().entry(targs).or_default() += 1;
    }
    let mut out: Vec<InstanceCount> = counts
        .into_iter()
        .map(|(item, by_types)| InstanceCount {
            item,
            total: by_types.values().sum(),
            per_types: by_types.values().copied().max().unwrap_or(0),
        })
        .collect();
    out.sort_by(|a, b| b.total.cmp(&a.total).then_with(|| a.item.cmp(&b.item)));
    out
}

/// The variable reads of the program that a write in their unit decides something about.
#[derive(Default)]
struct WrittenReads {
    copied: HashSet<crate::syntax::ExprId>,
    refilled: HashSet<crate::syntax::ExprId>,
}

/// `copied`: the reads lowering loads where they are evaluated (decision 578): in each unit
/// body of `prog` (a function, a clause, a `finally`, drop glue, an extern's model, a `const`
/// initialiser, each with the closures and `with` bodies nested in it), the reads of every name
/// the unit writes after its `let`: the root of an assignment's place or of a `&mut` borrow, and
/// a `destroy`, `discard` or `forget` operand (they clear an arena owner's slot). A superset of
/// the reads whose variable's slot can change between the read's evaluation and the statement
/// that consumes it. Only code that names a variable writes its slot, and only code nested in
/// the unit that binds it names it: a clause or a callee cannot name the unit's locals, and a
/// `&mut` handed to one is the borrow, which is in the set. Nothing else changes a slot in place:
/// a value of a non-`copy` type is moved by the read, and the checker allows only a re-assignment
/// of it after that (W-Move). By name within the unit: a shadowing `let` of a written name is
/// copied too.
///
/// `refilled`: those of a name the unit assigns, whole or a field of it, by the same measure: a
/// variable whose slot holds another value after its own was moved out.
fn written_reads(prog: &Program) -> WrittenReads {
    fn root(e: &Expr) -> Option<&str> {
        match &e.kind {
            ExprKind::Var(x) => Some(x),
            ExprKind::Field(b, _) | ExprKind::ReflectField(b, _) => root(b),
            _ => None,
        }
    }
    let bodies = (prog.fns.iter().map(|f| &f.body))
        .chain(prog.externs.iter().filter_map(|x| x.body.as_ref()))
        .chain(
            prog.handlers
                .iter()
                .flat_map(|h| (h.clauses.iter().map(|c| &c.body)).chain(h.finally.as_ref())),
        )
        .chain(
            prog.structs
                .iter()
                .filter_map(|s| s.drop.as_ref().map(|d| &d.body)),
        )
        .chain(prog.consts.iter().map(|c| &c.body));
    let mut out = WrittenReads::default();
    let mut written = HashSet::new();
    let mut assigned = HashSet::new();
    for b in bodies {
        written.clear();
        assigned.clear();
        crate::check::walk_block(b, &mut |e| match &e.kind {
            ExprKind::Assign(lhs, _) => {
                written.extend(root(lhs));
                assigned.extend(root(lhs));
            }
            ExprKind::Borrow(Mutability::Mut, lhs) => {
                written.extend(root(lhs));
            }
            ExprKind::Destroy { var, .. } | ExprKind::Discard(var) | ExprKind::Forget(var) => {
                written.insert(var.as_str());
            }
            _ => {}
        });
        if written.is_empty() {
            continue;
        }
        crate::check::walk_block(b, &mut |e| {
            if let ExprKind::Var(x) = &e.kind
                && written.contains(x.as_str())
            {
                out.copied.insert(e.id);
                if assigned.contains(x.as_str()) {
                    out.refilled.insert(e.id);
                }
            }
        });
    }
    out
}

/// Every `resume` and `cancel` of `prog` written inside a `shield` block: what the body it drives
/// suspends on outside the handler is inside that block too (core.md `shield` clause 3).
fn shielded_drives(prog: &Program) -> HashSet<crate::syntax::ExprId> {
    let mut out = HashSet::new();
    let bodies = (prog.handlers.iter())
        .flat_map(|h| (h.clauses.iter().map(|c| &c.body)).chain(h.finally.as_ref()));
    for b in bodies {
        crate::check::walk_block(b, &mut |e| {
            if let ExprKind::Shield(b) = &e.kind {
                crate::check::walk_block(b, &mut |e| {
                    if matches!(e.kind, ExprKind::Resume(..) | ExprKind::Cancel(_)) {
                        out.insert(e.id);
                    }
                });
            }
        });
    }
    out
}

/// An indirect call's argument and result types: the signature a closure function it may reach
/// has (types are monomorphic).
type CallSig = (Vec<MirTy>, MirTy);

/// The position of each name's first entry in a declaration list (`LowerCtx::named`).
type NameIndex<'p> = HashMap<&'p str, usize>;

struct LowerCtx<'a, 'p> {
    idx: &'a Index<'p>,
    /// The program's source map: where a root panic halts is a static `SourceMap::site`
    /// string (decision 4441).
    sources: &'a SourceMap,
    /// The program's layouts, laid out as types are lowered.
    layouts: Layouts,
    /// `mir_ty` of each named type met: a hit allocates nothing.
    named: HashMap<Ty, MirTy>,
    fns: Vec<MirFn>,
    instances: HashMap<UnitKey, String>,
    /// The release function of each type holding an arena, by the type without its regions
    /// (`LowerCtx::release_fn`).
    releases: HashMap<Ty, String>,
    next_id: usize,
    /// The last region identity minted (`FnBuilder::fresh_region`).
    next_region: usize,
    tracked_regs: HashMap<String, Vec<Ty>>,
    /// Every stored type a registry entry names, by glue kind − 1 (`glue_kind`).
    glue_kinds: Vec<Ty>,
    /// Closure literals with a capability parameter a handler other than the root's may serve:
    /// each is built per direct call, with the static identity of the capabilities it is given
    /// (`instantiate_closure`). One template per source literal and lowering context
    /// (`template_keys`): a function instance differing only in the literals its callback
    /// parameters are specialised to lowers the same literal to the same template, so a
    /// recursion handing a fresh literal on reaches its own instance (decision 1780).
    closure_templates: Vec<ClosureTemplate<'p>>,
    template_keys: HashMap<TemplateKey, usize>,
    /// The lowering context of each function or clause instance without its callback
    /// specialisation (`FnBuilder::tmpl_scope`).
    template_scopes: HashMap<UnitKey, usize>,
    /// Per template, capability tuple and the indices a `shield` covers among the literal's
    /// captured capabilities, then its capability parameters (`FnBuilder::closure_shields`).
    closure_insts: HashMap<(usize, Vec<CapId>, Vec<usize>), String>,
    /// Those literals' values, each with its literal's template: made per direct call in the
    /// caller or in a callee instance specialised to the literal.
    closure_lits: HashMap<String, usize>,
    /// The functions under the root's handlers of those literals whose values are not stubs
    /// (`FnRoles::STUB`, a capability parameter of a declared effect), by template, with what
    /// they bind their capability parameters to: a call supplying what they do not run as
    /// (`closures::runs_as_supplied`) instantiates the template instead.
    rooted_closures: HashMap<usize, (String, Vec<CapId>)>,
    /// The functions of literals built where each is made (`lower_closure_fn`), as under no
    /// `shield`, each with its literal in `closure_templates`, from which a call under a
    /// `shield` builds the function for the captures it covers.
    closure_sources: HashMap<String, usize>,
    /// Each indirect call's signature, its callback's capability effects by name (sorted) and
    /// the capabilities it supplies: none may reach a `rooted_closures` function that does not
    /// run as they are.
    indirect_caps: HashSet<(CallSig, Vec<String>, Vec<CapId>)>,
    /// The functions (by name) and clauses (`handler.op`) whose instance is being lowered, each
    /// with the epoch its lowering began at: a call of one already on the stack twice is not
    /// specialised to a literal whose template this instance made (`specialises`), so that
    /// recursion handing a fresh literal on nests no instances without end.
    lowering: Vec<(String, usize)>,
    lowering_epoch: usize,
    /// How many times each unit of `lowering` is on it: at most `INSTANCE_DEPTH`.
    unit_depth: HashMap<String, usize>,
    /// Every user handler instance made, interned (`intern`).
    insts: RefCell<HashMap<HandlerInst, Inst>>,
    /// Each pool region's backing allocator, recorded where the pool is made: a frame through
    /// the pool's `alloc` comes from that backing's storage by its static identity.
    pool_backings: HashMap<String, CapId>,
    /// What each function was made for (`FnRoles`), by name: a role may be known before the
    /// function is built (`mark_fn`).
    roles: HashMap<String, FnRoles>,
    /// Each finished function's index in `fns`.
    fn_index: HashMap<String, usize>,
    /// The functions pushed whose `MAY_STEP` waits on functions not settled yet.
    step_waits: StepWaits,
    /// Each suspending handler installation (by its body function), once its body is lowered.
    drives: HashMap<String, DriveCtx<'p>>,
    /// The installations whose drive a `resume` or `cancel` read (`drive_here`): one read
    /// while its body was lowered used the drive registered before the body's exits were known.
    drive_reads: RefCell<HashSet<String>>,
    /// Where each function's frame comes from when it is called recursively (R-FrameAlloc).
    frame_srcs: HashMap<String, FrameSrc>,
    /// The kind each clause is lowered at: a tail-resumptive one's `tail` (`ClauseKinds`).
    kinds: ClauseKinds,
    /// What the program's task groups need of its frames (`tasks::Groups`).
    groups: Groups,
    /// The task step function made for each closure literal function `task(f)` runs, by that
    /// function and the layout of the `with` frame whose drive steps the task.
    task_fns: HashMap<(String, LayoutId), String>,
    /// The start-guard function of each closure literal function with a guarded `move(…)`
    /// list: what its task runs when it is cancelled before it starts (R-Held clause 9).
    task_starts: HashMap<String, String>,
    /// Each closure literal function's environment layout.
    closure_envs: HashMap<String, LayoutId>,
    /// The plain function a foreign frame calls for each closure literal function that may
    /// step (`FnBuilder::foreign_callback`), by that function.
    foreign_entries: HashMap<String, String>,
    /// `with` frame layouts of handlers whose clauses or `finally` hold a `par`: their comm
    /// fields are per thread (`frame_field_place`).
    shared_frames: HashSet<LayoutId>,
    /// Each `with` frame layout's field indices by role.
    hframes: HashMap<LayoutId, hframe::HFrameLayout<'p>>,
    /// Every `par` site's verdict, in lowering order.
    pars: Vec<ParVerdict>,
    /// The C symbols linked externs call, in lowering order.
    foreign: Vec<ForeignDecl>,
    statics: Vec<StaticItem>,
    /// `needs_destroy_call`/`has_arena_owner` by region-stripped type: asked at every read; and
    /// `uninhabited`, asked at every binding.
    drop_memo: RefCell<HashMap<(Ty, DropQuery), bool>>,
    /// Per declaration list (an effect's ops, a handler's clauses, a struct's fields) by its
    /// address and length, the position of each name's first entry (`LowerCtx::named`): a perform finds
    /// its op and clause, a literal each field, in constant time, not by a scan of the list.
    by_name: RefCell<HashMap<(usize, usize), NameIndex<'p>>>,
    /// Per enum layout, the position of each variant's layout by name (`variant_layout`).
    variant_at: RefCell<HashMap<LayoutId, HashMap<String, usize>>>,
    /// The variable reads a later write in their unit may change (`written_reads`): each is
    /// loaded where it is evaluated, so a later operand cannot change it (decision 578).
    copied: HashSet<crate::syntax::ExprId>,
    /// Those whose variable the unit assigns (`written_reads`): what one moves out may not stay
    /// in the variable's slot (`moved_pool_cell`).
    refilled: HashSet<crate::syntax::ExprId>,
    /// The drives a `shield` encloses (`shielded_drives`).
    shielded_drives: HashSet<crate::syntax::ExprId>,
    /// Some `shield` is written.
    writes_shield: bool,
    /// `dyn` literals, their call dispatchers, instances and releases (`dynbox`).
    dyn_tables: dynbox::DynTables<'p>,
    /// Per `with` body (by address), the names its code may resolve against a binding outside
    /// it (`LowerCtx::with_names`).
    with_names: HashMap<*const Block, Rc<HashSet<&'p str>>>,
    /// Per `with` body (by address), whether it holds a structured exit (`LowerCtx::with_jumps`).
    with_jumps: HashMap<*const Block, bool>,
    /// The classes of the device ops lowered so far (`FnBuilder::device_operands`): the root
    /// authority `weir build --confine` has the kernel enforce (systems.md §26.2).
    authority: crate::native::confine::Authority,
    /// The units lowered from functions and clauses (`MirProgram::origins`).
    origins: Vec<mir::Origin>,
    /// What each unit's code costs, noted as it is lowered (`FnBuilder::note_cost`): only for
    /// `weir build --cost-report`.
    cost: Option<CostNotes>,
}

/// What lowering notes for the cost report: each unit's notes by symbol, and each suspending
/// perform's note with the handler instance and op whose clause the drive runs for it, which
/// may be lowered later (`LowerCtx::cost_lowered` names the clause once every unit is made).
#[derive(Default)]
struct CostNotes {
    notes: HashMap<String, Vec<cost::Note>>,
    performs: Vec<(String, usize, Inst, String)>,
}

/// The functions whose `MAY_STEP` is not settled yet: each calls (fallibly) a function still
/// being lowered or built later, and nothing else of it may suspend. `MAY_STEP` is the least
/// fixpoint over fallible calls (decision 10095): a recursion, direct or mutual, with no
/// suspension of its own settles as one that cannot suspend once every function it waits on
/// is known, and a function waiting on one that may suspend may suspend at once.
#[derive(Default)]
struct StepWaits {
    /// Per unsettled function, the callees it waits on.
    on: HashMap<String, Vec<String>>,
    /// Per callee, the unsettled functions waiting on it (stale once one settles).
    by: HashMap<String, Vec<String>>,
}

impl<'a, 'p> LowerCtx<'a, 'p> {
    /// Function `func`'s roles so far.
    fn roles_of(&self, func: &str) -> FnRoles {
        self.roles.get(func).copied().unwrap_or_default()
    }

    /// Adds `r` to function `func`'s roles, which it may have before it is built.
    fn mark_fn(&mut self, func: &str, r: FnRoles) {
        match self.roles.get_mut(func) {
            Some(roles) => *roles = *roles | r,
            None => {
                self.roles.insert(func.to_string(), r);
            }
        }
    }

    /// Adds a finished function, noting whether it may suspend: it suspends itself, a `with`
    /// drives it, or it calls one that may (`may_step_fn`). A call of itself, or of a function
    /// not settled yet, leaves it unsettled (`StepWaits`) until those are.
    pub(super) fn push_fn(&mut self, f: MirFn) {
        let name = f.name.clone();
        let may = (f.blocks.iter()).any(|b| matches!(b.term, Terminator::Suspend { .. }));
        let callees: Vec<String> = (f.blocks.iter())
            .flat_map(|b| b.stmts.iter().filter_map(fallible_callee))
            .filter(|&c| c != name)
            .map(str::to_string)
            .collect();
        self.fn_index.insert(name.clone(), self.fns.len());
        self.fns.push(f);
        self.note_steps(name, may, &callees);
    }

    /// Notes whether function `func`, which suspends itself if `may` and calls `callees`
    /// fallibly, may suspend, or else what it waits on, then settles what that decides.
    fn note_steps(&mut self, func: String, may: bool, callees: &[String]) {
        let mut waits: Vec<String> = Vec::new();
        let mut may = may || self.roles_of(&func).has(FnRoles::FORCED);
        for c in callees {
            if self.roles_of(c).has(FnRoles::MAY_STEP) {
                may = true;
            } else if self.unsettled(c) && !waits.contains(c) {
                waits.push(c.clone());
            }
        }
        if may {
            self.settle_stepping(func);
            return;
        }
        if !waits.is_empty() {
            for w in &waits {
                let by = self.step_waits.by.entry(w.clone()).or_default();
                by.push(func.clone());
            }
            self.step_waits.on.insert(func.clone(), waits);
        }
        if self.step_waits.by.contains_key(&func) {
            self.settle_waits();
        }
    }

    /// Function `func` may suspend, and so may every unsettled one waiting on it.
    fn settle_stepping(&mut self, func: String) {
        let mut work = vec![func];
        while let Some(g) = work.pop() {
            self.mark_fn(&g, FnRoles::MAY_STEP);
            let waits = &mut self.step_waits;
            waits.on.remove(&g);
            let waiting = waits.by.remove(&g).unwrap_or_default();
            work.extend(waiting.into_iter().filter(|w| waits.on.contains_key(w)));
        }
    }

    /// Settles every unsettled function no chain of waits leads from to a function not known
    /// yet: those wait only on each other, none suspending, so none may suspend.
    fn settle_waits(&mut self) {
        let waits = &mut self.step_waits;
        let known = |w: &String| self.fn_index.contains_key(w);
        let mut work: Vec<String> = (waits.on.iter())
            .filter(|(_, ws)| !ws.iter().all(known))
            .map(|(f, _)| f.clone())
            .collect();
        let mut blocked: HashSet<String> = work.iter().cloned().collect();
        while let Some(g) = work.pop() {
            for w in waits.by.get(&g).into_iter().flatten() {
                if waits.on.contains_key(w) && blocked.insert(w.clone()) {
                    work.push(w.clone());
                }
            }
        }
        waits.on.retain(|f, _| blocked.contains(f));
    }

    /// Whether function `func` is not settled yet: still being lowered (a recursion, or a
    /// closure template whose body reaches its own literal), built later, or waiting on one.
    fn unsettled(&self, func: &str) -> bool {
        !self.fn_index.contains_key(func) || self.step_waits.on.contains_key(func)
    }

    /// Whether function `func` may suspend: it was noted so, or it is not settled yet.
    pub(super) fn may_step_fn(&self, func: &str) -> bool {
        self.roles_of(func).has(FnRoles::MAY_STEP) || self.unsettled(func)
    }

    fn fresh_sym(&mut self, prefix: &str) -> String {
        let id = self.next_id;
        self.next_id += 1;
        let clean: String = prefix
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
            .collect();
        format!("w.{clean}.{id}")
    }

    /// The lowering context of an instance keyed by `key`, its callback specialisation left
    /// out: two instances differing only in the literals their callback parameters are
    /// specialised to lower each literal of their body to one template (`TemplateKey`).
    fn template_scope(&mut self, key: UnitKey) -> String {
        let n = self.template_scopes.len();
        format!("scope.{}", self.template_scopes.entry(key).or_insert(n))
    }

    /// `inst` as its clause runs in a drive a `shield` encloses: whatever it suspends on, all of
    /// it outside the `with`, is outside that `shield`.
    fn in_shield(&self, inst: &Inst) -> Inst {
        let shielded = (0..inst.caps.len()).filter(|&i| self.cap_suspends(&inst.caps[i]));
        self.intern(HandlerInst {
            shielded: shielded.collect(),
            in_shield: true,
            ..HandlerInst::clone(inst)
        })
    }

    /// `inst` as its clause answers a perform a `shield` encloses (`HandlerInst::covered`): `inst`
    /// itself where that says nothing more.
    fn covered(&self, inst: &Inst) -> Inst {
        let says =
            self.writes_shield && !inst.in_shield && inst.caps.iter().any(|c| self.cap_suspends(c));
        if !says {
            return inst.clone();
        }
        self.intern(HandlerInst {
            covered: true,
            ..HandlerInst::clone(inst)
        })
    }

    /// The one `Inst` of `inst`.
    fn intern(&self, inst: HandlerInst) -> Inst {
        let mut insts = self.insts.borrow_mut();
        if let Some(i) = insts.get(&inst) {
            return i.clone();
        }
        let i = Inst(Rc::new((insts.len(), inst.clone())));
        insts.insert(inst, i.clone());
        i
    }

    /// The CPU features a capability proves (systems.md §18.4, "An instance holds what its
    /// capabilities hold"): a feature handler's instance its feature and those it includes, a
    /// `Widest` arm's its level, any other handler instance those of the capabilities its Δ_inst
    /// holds, transitively. Such a token exists only past an installation whose test passed.
    fn cap_features(&self, c: &CapId) -> u8 {
        match c {
            CapId::User(inst) => {
                let own = (self.idx.handler(&inst.handler))
                    .and_then(Feature::of_handler)
                    .map_or(inst.isa, |f| inst.isa | feature_bits(f));
                (inst.caps.iter()).fold(own, |acc, c| acc | self.cap_features(c))
            }
            CapId::Root(_)
            | CapId::Opaque(_)
            | CapId::ArenaAlloc(_)
            | CapId::PoolAlloc(_)
            | CapId::ArenaFree(_) => 0,
        }
    }

    /// The features a `with` body is compiled with for installing `c`: those `c` proves
    /// (`cap_features`), but none for a `Widest` arm, whose level is for what the body calls
    /// with `c`.
    fn body_features(&self, c: &CapId) -> u8 {
        match c {
            CapId::User(inst) if inst.isa != 0 => 0,
            c => self.cap_features(c),
        }
    }

    /// The union of `caps`' features (`cap_features`).
    fn caps_features<'c>(&self, caps: impl IntoIterator<Item = &'c CapId>) -> u8 {
        caps.into_iter()
            .fold(0, |acc, c| acc | self.cap_features(c))
    }

    /// Begins lowering an instance of function or clause `unit`.
    fn enter_unit(&mut self, unit: String) {
        self.lowering_epoch += 1;
        *self.unit_depth.entry(unit.clone()).or_default() += 1;
        self.lowering.push((unit, self.lowering_epoch));
    }

    fn leave_unit(&mut self) {
        if let Some((unit, _)) = self.lowering.pop()
            && let Some(d) = self.unit_depth.get_mut(&unit)
        {
            *d -= 1;
        }
    }

    /// Refuses a new instance of `unit` (declared at `span`) inside `limit` instances of it
    /// being lowered: a recursion whose instances grow, which never ends. `inst` names the new
    /// instance.
    fn bound_instance_depth(
        &self,
        (unit, limit): (&str, usize),
        span: Span,
        inst: impl FnOnce() -> String,
    ) -> Res<()> {
        if self.unit_depth.get(unit).is_some_and(|&d| d >= limit) {
            return Err(outside(
                format_args!(
                    "`{unit}` is instantiated inside {limit} of its own instances, each \
                     a new one (the latest `{}`), so its monomorphisation would not end: a \
                     recursive call under a suspending or forwarding handler installed around \
                     it makes a new instance per level",
                    inst()
                ),
                span,
            ));
        }
        Ok(())
    }

    /// Whether a call of `unit` is specialised to the templated literal `t` it is handed: not
    /// once `unit` is on the lowering stack twice, the literal's template was made since its
    /// last entry and another template of the same literal was made since its first: recursion
    /// handing a literal that captures the callback it was handed makes a template of that
    /// literal per level without end. A template made before the last entry is finite in
    /// number, so the recursion reaches an instance already made (decision 1780); a literal's
    /// first template since the first entry is one per literal, so distinct literals nest
    /// `unit` finitely (a callback calling a function that hands `unit` a literal of its own).
    fn specialises(&self, unit: &str, t: usize) -> bool {
        let mut on = (self.lowering.iter())
            .filter(|(u, _)| u == unit)
            .map(|&(_, e)| e);
        let (Some(first), Some(second)) = (on.next(), on.next()) else {
            return true;
        };
        let last = on.next_back().unwrap_or(second);
        let tmpl = &self.closure_templates[t];
        tmpl.epoch < last
            || !(self.closure_templates.iter().enumerate().rev())
                .take_while(|(_, o)| o.epoch >= first)
                .any(|(k, o)| k != t && o.expr.is_some() && o.expr == tmpl.expr)
    }

    /// Whether blocks through `cid` come from an arena by its static identity: an arena's own
    /// capability, a pool backed by one, or a user `Alloc` handler whose capabilities reach one
    /// (`backing_path` follows the way).
    fn arena_backed(&self, cid: &CapId) -> bool {
        match cid {
            CapId::ArenaAlloc(_) | CapId::ArenaFree(_) => true,
            CapId::PoolAlloc(r) => {
                (self.pool_backings.get(r)).is_some_and(|b| self.arena_backed(b))
            }
            CapId::User(inst) => inst.caps.iter().any(|c| self.arena_backed(c)),
            CapId::Root(_) | CapId::Opaque(_) => false,
        }
    }
}

/// What a closure literal's function needs from the code that made it (`capture_closure_env`):
/// its environment's layout, and the bindings, capabilities and frames it points to.
#[derive(Clone)]
pub(super) struct ClosureSite<'p> {
    env_sname: LayoutId,
    vis: Visible,
    /// Per variable of `vis`: held in the environment by value, not as a pointer (R-Held clause
    /// 4: a `held` argument's `copy` captures, since its task may run after their frames end,
    /// and the values its `move(…)` list moves into the task).
    by_value: Vec<bool>,
    /// The variables of `vis`, by index, moved in and releasing an arena when dropped, as the
    /// `move(…)` list has them: the task's code takes each from the environment as its own local
    /// in that order, so what that code leaves goes back the last listed first.
    owned: Vec<usize>,
    clause_self: Option<(LayoutId, &'p HandlerDecl, Option<MirTy>)>,
    drive_site: Option<String>,
    drop_self: Option<(&'p StructDecl, Vec<Ty>, Option<String>)>,
    ty_subst: Vec<(String, Ty)>,
    refl: Vec<(String, ReflBind)>,
    reg_subst: HashMap<String, String>,
    checker_regions: HashMap<String, String>,
}

/// A closure literal's signature and what its function runs.
#[derive(Clone)]
pub(super) struct ClosureShape<'p> {
    clos_caps: &'p [crate::syntax::CapParam],
    params: Vec<(String, Ty, Span)>,
    ret: Ty,
    code: ClosureCode<'p>,
    par_branch: bool,
    span: Span,
}

/// What a closure literal's function runs over its environment.
#[derive(Clone, Copy)]
enum ClosureCode<'p> {
    /// Its body.
    Body(&'p Block),
    /// The guards of its `move(…)` list, first entry first: what its task runs when it is
    /// cancelled before it starts (R-Held clause 9, `LowerCtx::instantiate_task`).
    StartGuards(&'p [Moved]),
}

/// A `dyn` literal, kept to instantiate it per capability tuple.
#[derive(Clone)]
pub(super) struct DynLit<'p> {
    key: DynKey,
    /// The block's layout: field 0 the literal's number, then one per capture.
    env: LayoutId,
    /// Each capture's name and binding where the literal was made; `true` for a moved box.
    caps: Vec<(String, VarBinding, bool)>,
    clos_caps: &'p [crate::syntax::CapParam],
    params: &'p [Param],
    /// The parameters' and the result's types as the maker resolves them: a region its
    /// parameter types name is the maker's (a local pool's, `pools`), which no binding of the
    /// instance names (decision 14518).
    param_tys: Vec<Ty>,
    ret: Ty,
    body: &'p Block,
    span: Span,
    ty_subst: Vec<(String, Ty)>,
    refl: Vec<(String, ReflBind)>,
    reg_subst: HashMap<String, String>,
    checker_regions: HashMap<String, String>,
    /// Per region position (`dyn_regions`), the region where its maker has a pool.
    pools: Vec<Option<String>>,
}

// The unit builders: an instance of user code is built when a call first needs it, depth
// first, since its callers read the finished callee's facts (`may_step_fn`); every layer
// below reaches them here, in the parent that owns that recursion.
impl<'a, 'p> LowerCtx<'a, 'p> {
    /// The function `fn_sym` of a closure literal whose environment `site` laid out, and what it
    /// binds its capability parameters to. `caps` gives the static identity of each, for a
    /// literal instantiated at a call (`instantiate_closure`): a user handler is bound as given;
    /// else an allocator's is the root's or an arena's (through the pointer passed) by its
    /// region or the kind supplied, and any other is the root's or opaque. `shielded` lists
    /// (by index among its captured capabilities, then its capability parameters) those a
    /// `shield` lies between the `with` of and the call (`FnBuilder::closure_shields`).
    fn build_closure_fn(
        &mut self,
        site: &ClosureSite<'p>,
        shape: &ClosureShape<'p>,
        fn_sym: &str,
        caps: Option<&[CapId]>,
        shielded: &[usize],
    ) -> Res<Vec<CapId>> {
        let env_sname = site.env_sname;
        (self.closure_envs).insert(fn_sym.to_string(), env_sname);
        let env = UnitEnv {
            inline: Inline::Always,
            ty_subst: site.ty_subst.clone(),
            reg_subst: site.reg_subst.clone(),
            checker_regions: site.checker_regions.clone(),
            refl: site.refl.clone(),
            ..UnitEnv::default()
        };
        let mut sub = FnBuilder::for_unit(
            self,
            fn_sym.to_string(),
            MirTy::Unit,
            FnShape::Fallible,
            env,
        );
        sub.par_branch = shape.par_branch;
        let ret_subst = sub.subst_ty(&shape.ret);
        let ret_mty = sub.cx.mir_ty(&ret_subst, shape.span)?;
        sub.ret = ret_mty;
        let env_param = sub.add_param(MirTy::Ptr);

        // The environment's words, in `capture_closure_env`'s order.
        let mut words = 0..;
        // The regions whose pool a moved capture brings along: it lies in the environment.
        let mut brought = HashSet::new();
        for &i in &site.owned {
            let (n, vb) = &site.vis.vars[i];
            let fplace = sub.struct_ptr_field(env_param, env_sname, i);
            let ty = sub.subst_ty(&vb.ty);
            let own = sub.temp_local(fplace.ty, Rvalue::Use(Operand::Place(fplace)));
            sub.bind_var(n, own, ty, vb.region_id.clone(), None);
            brought.extend(sub.pool_places.keys().cloned());
        }
        for (i, (n, vb)) in site.vis.vars.iter().cloned().enumerate() {
            let fplace = sub.struct_ptr_field(env_param, env_sname, words.next().unwrap());
            if site.owned.contains(&i) {
                continue;
            }
            let at = if site.by_value[i] {
                sub.addr_of_place(fplace)
            } else {
                Operand::Place(fplace)
            };
            let lid = sub.temp_local(MirTy::Ptr, Rvalue::Use(at));
            if site.by_value[i] {
                let others = std::mem::take(&mut sub.pool_places);
                sub.bind_by_ref(n, vb, lid);
                brought.extend(sub.pool_places.keys().cloned());
                for (r, p) in others {
                    sub.pool_places.entry(r).or_insert(p);
                }
            } else {
                sub.bind_by_ref(n, vb, lid);
            }
        }
        for (i, (n, mut cb)) in site.vis.caps.iter().cloned().enumerate() {
            let word = words.next().unwrap();
            cb.shielded = shielded.contains(&i);
            if cb.pruned {
                sub.bind_inherited(n, cb, None);
                continue;
            }
            let fplace = sub.struct_ptr_field(env_param, env_sname, word);
            let lid = sub.temp_local(MirTy::Ptr, Rvalue::Use(Operand::Place(fplace)));
            sub.bind_inherited(n, cb, Some(Operand::local(lid, MirTy::Ptr)));
        }
        for (r, cid, _) in site.vis.frees.iter().cloned() {
            let fplace = sub.struct_ptr_field(env_param, env_sname, words.next().unwrap());
            let lid = sub.temp_local(MirTy::Ptr, Rvalue::Use(Operand::Place(fplace)));
            sub.extra_free_caps
                .insert(r, (cid, Operand::local(lid, MirTy::Ptr)));
        }
        // After the variables, so each pool is reached at its own address, not through
        // `bind_by_ref`'s binding of a variable owning it.
        for (r, _) in site.vis.pools.iter() {
            let fplace = sub.struct_ptr_field(env_param, env_sname, words.next().unwrap());
            if brought.contains(r) {
                continue;
            }
            let lid = sub.temp_local(MirTy::Ptr, Rvalue::Use(Operand::Place(fplace)));
            (sub.pool_places).insert(r.clone(), Place::deref(lid, MirTy::Pool));
        }
        if let Some((sname, hdecl, ans)) = &site.clause_self {
            let fplace = sub.struct_ptr_field(env_param, env_sname, words.next().unwrap());
            let lid = sub.temp_local(MirTy::Ptr, Rvalue::Use(Operand::Place(fplace)));
            sub.enter_clause(lid, (*sname, *hdecl, *ans), site.drive_site.clone());
        }
        if let Some((sdecl, stargs, home)) = &site.drop_self {
            let fplace = sub.struct_ptr_field(env_param, env_sname, words.next().unwrap());
            let lid = sub.temp_local(MirTy::Ptr, Rvalue::Use(Operand::Place(fplace)));
            sub.enter_glue(lid, sdecl, stargs.clone(), home.clone());
        }

        let mut given = caps.map(|c| c.iter());
        let mut bound = Vec::with_capacity(shape.clos_caps.len());
        for (j, cp) in shape.clos_caps.iter().enumerate() {
            let lid = sub.add_param(MirTy::Ptr);
            let role = sub.cx.idx.role(&cp.effect);
            let supplied = given.as_mut().and_then(|g| g.next());
            // An unwritten region is the enclosing unit's `_` (R-Home clause 5), unresolved in
            // `main`; one the closure binds itself (`for<r: region>`) is unresolved too, and
            // is the supplied handler's where one is given.
            let slot = cp.region.as_deref().unwrap_or(crate::syntax::AMBIENT);
            let reg = sub.region_of(slot);
            let unresolved = reg == slot;
            let cid = match supplied {
                Some(c @ CapId::User(inst)) => {
                    if let Some(r) = &inst.region
                        && unresolved
                    {
                        sub.reg_subst.insert(slot.to_string(), r.clone());
                    }
                    c.clone()
                }
                Some(c) if !role.allocator() => c.clone(),
                None if !role.allocator() => {
                    CapId::param(EffectKey::param(sub.cx.idx, cp, &sub.ty_subst))
                }
                _ if reg == HEAP_REG
                    || reg == crate::syntax::AMBIENT
                    || matches!(supplied, Some(CapId::Root(_))) =>
                {
                    if supplied.is_some() && unresolved {
                        sub.reg_subst.insert(slot.to_string(), HEAP_REG.to_string());
                    }
                    CapId::Root(if role == Role::Alloc {
                        RootEffect::Alloc
                    } else {
                        RootEffect::Free
                    })
                }
                // A pool's `alloc`: each block a node of the pool passed (decision 1781).
                _ if role == Role::Alloc
                    && (matches!(supplied, Some(CapId::PoolAlloc(_)))
                        || (supplied.is_none() && sub.pool_places.contains_key(&reg))) =>
                {
                    sub.pool_places
                        .insert(reg.clone(), Place::deref(lid, MirTy::Pool));
                    CapId::PoolAlloc(reg)
                }
                _ if role == Role::Alloc => {
                    sub.arena_places
                        .insert(reg.clone(), Place::deref(lid, MirTy::Arena));
                    CapId::ArenaAlloc(reg)
                }
                _ => CapId::ArenaFree(reg),
            };
            bound.push(cid.clone());
            let at = Operand::local(lid, MirTy::Ptr);
            let shielded = shielded.contains(&(site.vis.caps.len() + j));
            sub.bind_cap(&cp.name, cid, at, shielded);
        }
        for (name, ty, ty_span) in &shape.params {
            let pty = sub.subst_ty(ty);
            let pmty = sub.cx.mir_ty(&pty, *ty_span)?;
            let lid = sub.add_param(pmty);
            // A parameter borrowing an owner names its argument's region (`with_lock`'s
            // `|p: &mut Pool|`), here a fresh one the body's types reach by the parameter's
            // name (R-Home clause 15): the parameter's bare name may be a region the closure's
            // environment holds a pool of.
            let owner = match &pty {
                Ty::Borrow(_, t, _) => &**t,
                t => t,
            };
            let rid = matches!(owner, Ty::Owner(..)).then(|| sub.fresh_region(name));
            sub.bind_var(name, lid, pty, rid, None);
        }

        match shape.code {
            ClosureCode::Body(body) => sub.lower_fn_body(body, ret_subst, ret_mty)?,
            ClosureCode::StartGuards(moves) => sub.lower_start_guards(moves)?,
        }
        let mfn = sub.finish();
        self.push_fn(mfn);
        Ok(bound)
    }

    /// Where a step function's frame comes from when the call's argument `arg` is capability
    /// `cid` (`path` leads to `arg` itself), R-FrameAlloc's: the root `Alloc`'s heap, else a frame
    /// chunk through the capability's own backing pair, so its `alloc` runs, a user handler's
    /// clause included (never the storage behind it by static identity).
    pub(super) fn frame_src_of(
        &mut self,
        cid: &CapId,
        arg: usize,
        path: Vec<Hop>,
    ) -> Res<FrameSrc> {
        let backing = match cid {
            CapId::Root(RootEffect::Alloc) => return Ok(FrameSrc::Heap),
            CapId::ArenaAlloc(_) => Operand::RtAddr(RtFn::ArenaBacking),
            CapId::PoolAlloc(_) => Operand::RtAddr(RtFn::PoolBacking),
            CapId::User(inst) => {
                let inst = inst.clone();
                Operand::FnAddr(self.backing_trampoline(&inst, Span::default())?)
            }
            _ => return Err(format!("a frame through `{}`", cid.effect()).into()),
        };
        Ok(FrameSrc::Chunk { arg, path, backing })
    }

    pub(super) fn instantiate_fn(
        &mut self,
        f: &'p FnDecl,
        targs: &[Ty],
        caps: &[CapId],
        spec: CallSpec,
    ) -> Res<String> {
        let key_targs: Vec<Ty> = targs.iter().map(Ty::erase_regions).collect();
        let key = UnitKey::Fn {
            name: f.name.clone(),
            targs: key_targs.clone(),
            caps: caps.to_vec(),
            spec: spec.clone(),
        };
        if let Some(sym) = self.instances.get(&key) {
            return Ok(sym.clone());
        }
        self.bound_instance_depth((&f.name, INSTANCE_DEPTH), f.span, || {
            let mut inst = String::new();
            sketch_inst(&f.name, &key_targs, caps, 4, &mut inst);
            inst
        })?;
        let scope = self.template_scope(UnitKey::Fn {
            name: f.name.clone(),
            targs: key_targs.clone(),
            caps: caps.to_vec(),
            spec: CallSpec {
                closures: Vec::new(),
                ..spec.clone()
            },
        });
        let sym = self.fresh_sym(&format!("fn.{}", mangle_inst(&f.name, &key_targs)));
        self.instances.insert(key, sym.clone());
        let frame_at = (f.caps.iter()).position(|c| self.idx.role(&c.effect) == Role::Alloc);
        if let Some(i) = frame_at {
            let src = self.frame_src_of(&caps[i], i, Vec::new())?;
            self.frame_srcs.insert(sym.clone(), src);
        }

        let tsub = subst_for(&f.tparams, &key_targs);
        let ret_sub = f.ret.subst_ty(&tsub);
        let ret_mty = self.mir_ty(&ret_sub, f.ret_span)?;
        // Every instance takes the declaration's hint: no syntax names one instance.
        self.origins.push(mir::Origin {
            sym: sym.clone(),
            item: self.shown(&f.name).to_string(),
            at: f.span,
            hint: f.inline,
        });
        let env = UnitEnv {
            at: f.span,
            tmpl_scope: Some(scope),
            features: self.caps_features(caps),
            inline: f.inline.map_or(Inline::Auto, Inline::from),
            ty_subst: subst_for(&f.tparams, targs),
            reg_subst: spec.reg_args.into_iter().collect(),
            frame_cap: frame_at.map(|i| caps[i].clone()),
            ..UnitEnv::default()
        };
        let mut fb = FnBuilder::for_unit(self, sym.clone(), ret_mty, FnShape::Fallible, env);
        for (i, (cp, cid)) in f.caps.iter().zip(caps).enumerate() {
            let lid = fb.add_param(MirTy::Ptr);
            let at = Operand::local(lid, MirTy::Ptr);
            fb.bind_cap(&cp.name, cid.clone(), at, spec.shielded.contains(&i));
        }
        for preg in spec.pool_regs {
            let lid = fb.add_param(MirTy::Ptr);
            fb.pool_places.insert(preg, Place::deref(lid, MirTy::Pool));
        }
        fb.bind_arena_regs(spec.arena_regs);
        let first = fb.params.len();
        for (i, p) in f.params.iter().enumerate() {
            let pty = fb.subst_ty(&p.ty);
            let mty = fb.cx.mir_ty(&pty, p.ty_span)?;
            let alias = fb.cx.param_alias(&pty, &mty);
            let lid = fb.add_param_with(mty, alias);
            // A pool passed by value whose region the caller has a pool of stays in the
            // caller's cell for it (its pointer among `pool_regs`, which the caller stored the
            // value into, `pass_moved_pools`): the parameter is bound there, so every address
            // taken of the pool before the call still reads it (R-Owner clause 1).
            if matches!(pty, Ty::Owner(RegionClass::Pool, ..))
                && let Some(r) = fb.reg_subst.get(&p.name).cloned()
                && let Some(cell) = fb.pool_places.get(&r).cloned()
            {
                fb.bind_at(&p.name, cell, pty, Some(r));
                continue;
            }
            // An arena passed by value is this parameter now: the region the caller passed for
            // it, which the parameter's brand and the callee's types name, is the parameter's,
            // so a callee borrowing it shares the caller's instance. A pool not in a caller's
            // cell (above), or an owner with no such region, has a fresh one: its bare name may
            // be a region the caller passed a pool of (`pool_regs`).
            let r_id = match pty {
                Ty::Owner(RegionClass::Pool, ..) => Some(fb.fresh_region(&p.name)),
                Ty::Owner(..) => {
                    (fb.reg_subst.get(&p.name).cloned()).or_else(|| Some(fb.fresh_region(&p.name)))
                }
                _ => fb.reg_subst.get(&p.name).cloned(),
            };
            let clos = (spec.closures.iter().find(|(j, ..)| *j == i))
                .map(|(_, func, sh)| fb.cx.closure_info(func.clone(), sh));
            fb.bind_var(&p.name, lid, pty, r_id, clos);
        }
        let ret = fb.subst_ty(&f.ret);
        fb.cx.enter_unit(f.name.clone());
        let body = fb.lower_fn_body(&f.body, ret, ret_mty);
        fb.cx.leave_unit();
        body.map_err(|o| {
            let mut unit = String::from("`");
            sketch_inst(&f.name, &key_targs, &[], 0, &mut unit);
            unit.push('`');
            o.within(unit, f.span)
        })?;
        let mut mir_fn = fb.finish();
        mir_fn.claims = (self.idx.fn_claims(&f.name)).map(|of| Claimed {
            first,
            of: of.clone(),
        });
        self.push_fn(mir_fn);
        Ok(sym)
    }

    pub(super) fn instantiate_clause(
        &mut self,
        decl: &'p HandlerDecl,
        inst: &Inst,
        cl: &'p Clause,
        ret_ty: &Ty,
        ret_span: Span,
    ) -> Res<String> {
        self.instantiate_clause_spec(decl, inst, cl, ret_ty, ret_span, &[])
    }

    /// As `instantiate_clause`, with callback parameters specialised to the closure literal
    /// passed when it may suspend (decision 355).
    fn instantiate_clause_spec(
        &mut self,
        decl: &'p HandlerDecl,
        inst: &Inst,
        cl: &'p Clause,
        ret_ty: &Ty,
        ret_span: Span,
        closures: &[(usize, String, Vec<usize>)],
    ) -> Res<String> {
        let key = UnitKey::Clause {
            inst: inst.clone(),
            op: cl.op.clone(),
            closures: closures.to_vec(),
        };
        if let Some(sym) = self.instances.get(&key) {
            return Ok(sym.clone());
        }
        let unit = format!("{}.{}", decl.name, cl.op);
        // A canonical handler is installed only by `canon` resolution (R-Canon clause 10), so
        // its clauses' instances nest along a chain of canonical instances the checker resolved
        // within `CANON_LIMIT` (decision 15351): that bound, not `INSTANCE_DEPTH`, is theirs.
        let limit = match self.idx.is_canonical(&decl.name) {
            true => crate::check::CANON_LIMIT,
            false => INSTANCE_DEPTH,
        };
        self.bound_instance_depth((&unit, limit), cl.span, || {
            let mut sketch = String::new();
            inst.sketch(4, &mut sketch);
            format!("{sketch}.{}", cl.op)
        })?;
        let scope = self.template_scope(UnitKey::Clause {
            inst: inst.clone(),
            op: cl.op.clone(),
            closures: Vec::new(),
        });
        let sym = self.fresh_sym(&format!(
            "cl.{}.{}",
            mangle_inst(&decl.name, &inst.targs),
            cl.op
        ));
        self.instances.insert(key, sym.clone());

        let tsub = subst_for(&decl.tparams, &inst.targs);
        let frame_sname = self.handler_frame(decl, &inst.targs, inst.ans)?;
        let frame_at = (decl.caps.iter()).position(|c| self.idx.role(&c.effect) == Role::Alloc);
        if let Some(j) = frame_at {
            let fi = self.hframe_index(frame_sname, HField::Cap(&decl.caps[j].name))?;
            let src = self.frame_src_of(&inst.caps[j], 0, vec![Hop::Field(frame_sname, fi)])?;
            self.frame_srcs.insert(sym.clone(), src);
        }
        let ret_mty = self.mir_ty(ret_ty, ret_span)?;
        // A prelude `terminal` clause (`PanicIsFatal`, `RtFailsafe`) is a one-op forwarder called
        // only from cold trap paths, where LLVM's threshold is 0: reading the site it forwards
        // from its frame (decision 4441) would cost it its inlining (decision 4443).
        let prelude_terminal =
            cl.kind == Kind::Terminal && cl.span.file == crate::syntax::FileId::Prelude;
        let in_place = self.kinds.in_place(cl);
        self.origins.push(mir::Origin {
            sym: sym.clone(),
            item: format!("{}.{}", self.shown(&decl.name), cl.op),
            at: cl.span,
            hint: cl.inline,
        });
        // A user's hint replaces that default both ways: `never` keeps a `tail` clause a call.
        let inline = match cl.inline {
            Some(hint) => Inline::from(hint),
            None if self.kinds.kind(cl) == Kind::Tail || prelude_terminal => Inline::Always,
            None => Inline::Auto,
        };
        let env = UnitEnv {
            at: cl.span,
            tmpl_scope: Some(scope),
            features: self.caps_features(&inst.caps),
            inline,
            ty_subst: tsub,
            frame_cap: frame_at.map(|j| inst.caps[j].clone()),
            ..UnitEnv::default()
        };
        let mut fb = FnBuilder::for_unit(self, sym.clone(), ret_mty, FnShape::Fallible, env);

        let self_lid = fb.add_param(MirTy::Ptr);
        fb.enter_clause(self_lid, (frame_sname, decl, inst.ans), inst.site.clone());
        fb.in_clause = true;
        fb.in_shield = inst.in_shield;
        fb.clause_suspends = fb.cx.kinds.kind(cl).suspends();

        fb.bind_frame_caps(self_lid, frame_sname, decl, inst)?;

        for (i, p) in cl.params.iter().enumerate() {
            let pty = fb.subst_ty(&p.ty);
            let mty = fb.cx.mir_ty(&pty, p.ty_span)?;
            // A clause that holds its continuation may run the performer's code (`resume`)
            // before it returns, which uses the storage again: only one that returns first
            // is called as a function is.
            let alias = if cl.cont.is_none() {
                fb.cx.param_alias(&pty, &mty)
            } else {
                Alias::May
            };
            let lid = fb.add_param_with(mty, alias);
            let r_id = matches!(pty, Ty::Owner(..)).then(|| fb.fresh_region(&p.name));
            let clos = (closures.iter().find(|(j, ..)| *j == i))
                .map(|(_, func, sh)| fb.cx.closure_info(func.clone(), sh));
            fb.bind_var(&p.name, lid, pty, r_id, clos);
        }
        if let Some(k) = cl.cont.as_deref() {
            if in_place {
                fb.in_place = Some((k, ret_ty.clone()));
            } else {
                let eff_args: Vec<Ty> = (decl.effect_args.iter())
                    .map(|(t, _)| t.subst_ty(&fb.ty_subst))
                    .collect();
                let (_, _, op_ret) = (fb.cx)
                    .op_subst_for(&decl.effect, &eff_args, &cl.op)
                    .ok_or_else(|| format!("unknown op `{}.{}`", decl.effect, cl.op))?;
                let lid = fb.add_param(MirTy::Ptr);
                if op_ret != Ty::Unit && submits_device_op(cl) {
                    fb.hand_cont = Some(k.to_string());
                }
                fb.bind_var(k, lid, Ty::Cont(Box::new(op_ret), cl.kind), None, None);
                if inst.covered {
                    fb.covered = Some((k, fb.covered_caps(inst)));
                }
                fb.tail_drives = crate::check::tail_drives(&cl.body);
            }
        }

        let ret_dst = fb.new_local(ret_mty);
        let ret_bb = fb.new_block();
        fb.ret_exit = Some(RetTarget {
            dst: ret_dst,
            ty: ret_ty.clone(),
            mty: ret_mty,
            exit_bb: ret_bb,
            reach: false,
            terminal: cl.kind == Kind::Terminal,
        });
        fb.cx.enter_unit(unit);
        let body = fb.lower_block_typed(&cl.body, Some(ret_ty));
        fb.cx.leave_unit();
        let Lowered {
            op: res, ty: cty, ..
        } = body.map_err(|o| {
            let mut sketch = String::from("the `");
            sketch_inst(&decl.name, &inst.targs, &[], 0, &mut sketch);
            o.within(format!("{sketch}.{}` clause", cl.op), cl.span)
        })?;
        let ret_info = fb.ret_exit.clone().unwrap();
        let mut final_mty = ret_info.mty;
        if *ret_ty == Ty::Never && cty != Ty::Never {
            final_mty = fb.cx.mir_ty(&cty, ret_span)?;
            fb.ret = final_mty;
            fb.locals[ret_dst.0 as usize] = final_mty;
        } else if *ret_ty == Ty::Never && ret_info.ty != Ty::Never {
            fb.ret = final_mty;
        }
        if let Some(op) = res {
            if cl.kind == Kind::Terminal {
                fb.emit_unreachable();
            } else {
                fb.leave_scopes(0, Leaving::Exit)?;
                if ret_info.reach {
                    fb.assign(Place::local(ret_dst, final_mty), Rvalue::Use(op));
                    fb.terminate(Terminator::Goto(ret_bb));
                } else {
                    fb.emit_return_ok(op);
                }
            }
        } else {
            fb.emit_unreachable();
        }
        fb.cur = Some(ret_bb);
        if ret_info.reach && cl.kind != Kind::Terminal {
            fb.emit_return_ok(Operand::local(ret_dst, final_mty));
        } else {
            fb.emit_unreachable();
        }
        let mir_fn = fb.finish();
        self.push_fn(mir_fn);
        Ok(sym)
    }

    /// How a linked extern's value of type `ty` crosses to C: an `Option` (of a pointer, by
    /// W-Link) as its pointer or null.
    fn c_pass(&mut self, ty: &Ty, span: Span) -> Res<CPass> {
        let mty = self.mir_ty(ty, span)?;
        Ok(match (ty, mty) {
            (Ty::Named(n, None, _), MirTy::Struct(id)) if n == "Option" => CPass::Nullable(id),
            _ => CPass::Plain(mty),
        })
    }

    fn instantiate_extern(&mut self, ext: &'p ExternDecl) -> Res<String> {
        let key = UnitKey::Extern {
            name: ext.name.clone(),
        };
        if let Some(sym) = self.instances.get(&key) {
            return Ok(sym.clone());
        }
        let externs = &self.idx.program().externs;
        if let Some(def) = ext.defined_in(externs) {
            return self.instantiate_extern(def);
        }
        if let Some((s, t)) = ext.as_static() {
            let sym = match &s.sym {
                Some(sym) => {
                    match s.external {
                        true => own_symbol(sym, ext.span)?,
                        false => new_symbol(sym, ext.span)?,
                    }
                    // C's storage may have several names here, and one definition there.
                    if self.statics.iter().any(|s| s.sym == *sym) {
                        return Ok(sym.clone());
                    }
                    sym.clone()
                }
                None => self.fresh_sym(&format!("static.{}", ext.name)),
            };
            let mty = self.mir_ty(t, ext.ret_span)?;
            let (size, align) = self.layouts.type_layout(mty);
            self.statics.push(StaticItem {
                sym: sym.clone(),
                // An empty one has an address of its own too.
                size: size.max(1),
                align,
                thread: s.thread,
                linkage: match (s.external, &s.sym) {
                    (true, _) => StaticLinkage::External,
                    (false, Some(_)) => StaticLinkage::Defined,
                    (false, None) => StaticLinkage::Internal,
                },
            });
            self.instances.insert(key, sym.clone());
            return Ok(sym);
        }
        if ext.link.is_some() {
            let sym = ext.symbol().map(str::to_string);
            if let Some(sym) = &sym {
                own_symbol(sym, ext.span)?;
            }
            let name = self.fresh_sym("c");
            let mut params = Vec::with_capacity(ext.params.len());
            for p in &ext.params {
                params.push(self.c_pass(&p.ty, p.ty_span)?);
            }
            let ret = self.c_pass(&ext.ret, ext.ret_span)?;
            self.foreign.push(ForeignDecl {
                name: name.clone(),
                sym,
                ret,
                params,
            });
            self.instances.insert(key, name.clone());
            return Ok(name);
        }
        let sym = self.fresh_sym(&format!("ext.{}", ext.name));
        self.instances.insert(key, sym.clone());

        let mut param_mtys = Vec::with_capacity(ext.params.len());
        for p in &ext.params {
            param_mtys.push(self.mir_ty(&p.ty, p.ty_span)?);
        }
        let ret_mty = self.mir_ty(&ext.ret, ext.ret_span)?;
        let fallible = ext.abi == crate::syntax::Abi::CUnwind;
        let mut fb = FnBuilder::new(self, sym.clone(), ret_mty, FnShape::fallible_if(fallible));
        for (p, mty) in ext.params.iter().zip(param_mtys) {
            let lid = fb.add_param(mty);
            let r_id = matches!(p.ty, Ty::Owner(..)).then(|| p.name.clone());
            fb.bind_var(&p.name, lid, p.ty.clone(), r_id, None);
        }
        let body = (ext.body.as_ref()).expect("an unlinked extern has a body (W-Link clause 2)");
        fb.lower_fn_body(body, ext.ret.clone(), ret_mty)?;
        let mir_fn = fb.finish();
        self.push_fn(mir_fn);
        Ok(sym)
    }

    /// The drop glue of `decl[targs]` (its region written `home`), called with the value's
    /// address, then `extra_caps` (what its fields' glue performs), `caps` (its `drop` block's),
    /// the reclaim `Free` of each region in `free_caps`, the `Free[r]` its fields' glue takes
    /// for each region in `glue_frees`, and, when `home_pool`, the pool owning `home`.
    #[allow(clippy::too_many_arguments)]
    fn instantiate_glue(
        &mut self,
        decl: GlueDecl<'p>,
        targs: &[Ty],
        home: Option<String>,
        caps: &[CapId],
        extra_caps: &[CapId],
        free_caps: &BTreeMap<String, CapId>,
        glue_frees: &BTreeMap<String, CapId>,
        home_pool: bool,
    ) -> Res<String> {
        let key_targs: Vec<Ty> = targs.iter().map(Ty::erase_regions).collect();
        let key = UnitKey::Glue {
            name: decl.name().to_string(),
            targs: key_targs.clone(),
            home: home.clone(),
            caps: caps.to_vec(),
            extra_caps: extra_caps.to_vec(),
            free_caps: free_caps.clone(),
            glue_frees: glue_frees.clone(),
            home_pool,
        };
        if let Some(sym) = self.instances.get(&key) {
            return Ok(sym.clone());
        }
        let mname = mangle_inst(decl.name(), &key_targs);
        let prefix = match decl {
            GlueDecl::Struct(_) => "drop",
            GlueDecl::Enum(_) => "drop_enum",
        };
        let sym = self.fresh_sym(&format!("{prefix}.{mname}"));
        self.instances.insert(key, sym.clone());
        let layout = self.ensure_glue_layout(decl, &key_targs)?;

        let env = UnitEnv {
            inline: Inline::Always,
            ty_subst: subst_for(decl.tparams(), targs),
            ..UnitEnv::default()
        };
        let mut fb = FnBuilder::for_unit(self, sym.clone(), MirTy::Unit, FnShape::Fallible, env);
        let self_lid = fb.add_param(MirTy::Ptr);
        for cid in extra_caps {
            let lid = fb.add_param(MirTy::Ptr);
            let op = Operand::local(lid, MirTy::Ptr);
            fb.bind_cap("extra_cap", cid.clone(), op, false);
        }
        // Glue takes no A edge (R-DropRow), so a `once` wait in it is under its own `shield`
        // (`shield` clause 4) whether or not one covers the `destroy`.
        if let Some(d) = decl.drop() {
            for (cp, cid) in d.caps.iter().zip(caps) {
                let lid = fb.add_param(MirTy::Ptr);
                let op = Operand::local(lid, MirTy::Ptr);
                fb.bind_cap(&cp.name, cid.clone(), op, false);
            }
        }
        for (reg, cid) in free_caps {
            let lid = fb.add_param(MirTy::Ptr);
            let op = Operand::local(lid, MirTy::Ptr);
            fb.extra_free_caps.insert(reg.clone(), (cid.clone(), op));
        }
        for (reg, cid) in glue_frees {
            let lid = fb.add_param(MirTy::Ptr);
            let op = Operand::local(lid, MirTy::Ptr);
            fb.glue_free_caps.insert(reg.clone(), (cid.clone(), op));
        }
        if home_pool && let Some(h) = &home {
            let lid = fb.add_param(MirTy::Ptr);
            fb.pool_places
                .insert(h.clone(), Place::deref(lid, MirTy::Pool));
        }
        match decl {
            GlueDecl::Struct(s) => fb.struct_glue_body(s, self_lid, layout, targs, home)?,
            GlueDecl::Enum(e) => fb.enum_glue_body(e, self_lid, layout, home.as_deref())?,
        }
        let mir_fn = fb.finish();
        self.push_fn(mir_fn);
        Ok(sym)
    }

    /// Literal `l`'s function for capabilities `caps`: the block, the capabilities, a word per
    /// region position (`dyn_regions`), then the parameters; each capture is a place in the
    /// block.
    fn build_dyn_inst(&mut self, l: usize, caps: &DynCaps) -> Res<()> {
        let lit = self.dyn_tables.lits[l].clone();
        let sym = self.fresh_sym("dyn.fn");
        self.dyn_tables.insts.insert((l, caps.clone()), sym.clone());
        let (caps, shielded) = caps;
        self.dyn_frame_src(&sym, &lit.key.0, caps)?;
        let env = UnitEnv {
            ty_subst: lit.ty_subst,
            reg_subst: lit.reg_subst,
            checker_regions: lit.checker_regions,
            refl: lit.refl,
            ..UnitEnv::default()
        };
        let mut sub = FnBuilder::for_unit(self, sym, MirTy::Unit, FnShape::Fallible, env);
        let ret = lit.ret;
        let ret_mty = sub.cx.mir_ty(&ret, lit.span)?;
        sub.ret = ret_mty;
        let block = sub.add_param(MirTy::Ptr);
        for (i, (n, vb, _)) in lit.caps.into_iter().enumerate() {
            let fplace = sub.struct_ptr_field(block, lit.env, i + 1);
            let at = sub.addr_of_place(fplace);
            let lid = sub.temp_local(MirTy::Ptr, Rvalue::Use(at));
            sub.bind_by_ref(n, vb, lid);
        }
        for (i, (cp, cid)) in lit.clos_caps.iter().zip(caps).enumerate() {
            let lid = sub.add_param(MirTy::Ptr);
            match cid {
                CapId::ArenaAlloc(r) | CapId::ArenaFree(r) => {
                    (sub.arena_places).insert(r.clone(), Place::deref(lid, MirTy::Arena));
                }
                CapId::PoolAlloc(r) => {
                    (sub.pool_places).insert(r.clone(), Place::deref(lid, MirTy::Pool));
                }
                _ => {}
            }
            let at = Operand::local(lid, MirTy::Ptr);
            sub.bind_cap(&cp.name, cid.clone(), at, shielded.contains(&i));
        }
        for r in lit.pools {
            let lid = sub.add_param(MirTy::Ptr);
            if let Some(r) = r {
                (sub.pool_places).insert(r, Place::deref(lid, MirTy::Pool));
            }
        }
        for (p, pty) in lit.params.iter().zip(lit.param_tys) {
            let pmty = sub.cx.mir_ty(&pty, p.ty_span)?;
            let lid = sub.add_param(pmty);
            sub.bind_var(&p.name, lid, pty, None, None);
        }
        sub.lower_fn_body(lit.body, ret, ret_mty)?;
        let f = sub.finish();
        self.push_fn(f);
        Ok(())
    }

    /// `fn(env, p, size, align)` over user `Alloc` instance `inst`: its `alloc` clause when `p`
    /// is null, else its `free` clause, `env` being its frame. A backing's `alloc` is `tail`
    /// (R-Owner), so neither returns by an unwind.
    pub(super) fn backing_trampoline(&mut self, inst: &Inst, span: Span) -> Res<String> {
        let key = UnitKey::Backing { inst: inst.clone() };
        if let Some(sym) = self.instances.get(&key) {
            return Ok(sym.clone());
        }
        let sym = self.fresh_sym("backing");
        self.instances.insert(key, sym.clone());
        let usize_ty = MirTy::Fixed(IntTy::Usize);
        let mut fb = FnBuilder::new(self, sym.clone(), MirTy::Ptr, FnShape::Plain);
        let env = Operand::local(fb.add_param(MirTy::Ptr), MirTy::Ptr);
        let p = Operand::local(fb.add_param(MirTy::Ptr), MirTy::Ptr);
        let size = Operand::local(fb.add_param(usize_ty), usize_ty);
        let align = Operand::local(fb.add_param(usize_ty), usize_ty);
        let (alloc_bb, free_bb) = (fb.new_block(), fb.new_block());
        fb.branch(p.clone(), free_bb, alloc_bb);
        fb.cur = Some(alloc_bb);
        let l = fb.layout_value(size.clone(), align.clone())?;
        if let Some(m) = fb.invoke_user_op(inst, ALLOC_OP, env.clone(), vec![l], span)? {
            let p = fb.fitted(m, size.clone(), align)?;
            fb.emit_return_ok(p);
        }
        fb.cur = Some(free_bb);
        let m = fb.mem_value(p, size)?;
        if fb
            .invoke_user_op(inst, FREE_OP, env, vec![m], span)?
            .is_some()
        {
            fb.emit_return_ok(Operand::NullPtr);
        }
        let f = fb.finish();
        self.push_fn(f);
        Ok(sym)
    }

    /// Lowers export `f`, which C calls by `sym`: its capabilities are the root's, as `main`'s.
    fn export(&mut self, f: &'p FnDecl, sym: &str) -> Res<()> {
        new_symbol(sym, f.span)?;
        let caps = (f.caps.iter())
            .map(|cp| match RootEffect::from_name(&cp.effect) {
                Some(e) => Ok(CapId::Root(e)),
                None => self.root_linked(cp),
            })
            .collect::<Res<Vec<_>>>()?;
        let spec = CallSpec {
            reg_args: vec![(AMBIENT.to_string(), HEAP_REG.to_string())],
            ..CallSpec::default()
        };
        let inner = self.instantiate_fn(f, &[], &caps, spec)?;
        let ret = match self.idx.handed(&f.ret) {
            Some(_) => handles::HANDLE,
            None => self.mir_ty(&f.ret, f.ret_span)?,
        };
        self.mark_fn(sym, FnRoles::EXPORT);
        self.root_entry(f, &inner, &caps, ret, Some(sym))?;
        Ok(())
    }

    /// What the native root supplies `main`'s capability `cp` of a foreign effect (W-Root clause
    /// 6): its effect's `link` handler, fieldless and not generic, over the root's own
    /// capabilities, as `root_entry` installs it. The model is never the root's natively.
    pub(super) fn root_linked(&self, cp: &CapParam) -> Res<CapId> {
        let idx = self.idx;
        let link = (idx.foreign_handler(&cp.effect, crate::syntax::Foreign::Link))
            .ok_or_else(|| outside(format_args!("root `{}`", cp.effect), cp.span))?;
        let caps = (link.caps.iter())
            .map(|c| {
                RootEffect::from_name(&c.effect)
                    .map(CapId::Root)
                    .ok_or_else(|| outside(format_args!("root `{}`", c.effect), c.span))
            })
            .collect::<Res<Vec<_>>>()?;
        Ok(CapId::User(
            self.intern(HandlerInst {
                handler: link.name.clone(),
                targs: Vec::new(),
                arena_regs: Vec::new(),
                effect: EffectKey::of(idx, &link.effect, &[]),
                caps,
                pools: Vec::new(),
                // Its ops are `tail` or `terminal`: no abort lands at the root's installation.
                ans: None,
                // The root's one region is the heap.
                region: idx
                    .carries_region(&link.effect)
                    .then(|| HEAP_REG.to_string()),
                args: Vec::new(),
                site: None,
                shielded: Vec::new(),
                in_shield: false,
                covered: false,
                isa: 0,
            }),
        ))
    }

    /// The binary's entry when `main` (instance `main_sym`) names a foreign effect: it takes
    /// what C `main` passes `main`, and installs each `CapId::User` of `caps` (`root_linked`)
    /// as a `with` installs it, its frame's capabilities the root's (null natively, as C `main`
    /// passes them), around one call of `main`, then runs the handler's `finally` if any. A
    /// clause is called directly from where `main` performs, so a perform is a call of its
    /// linked symbol after inlining (research/ffi.md §6 E1).
    ///
    /// With `c`, the entry is what C calls an export by instead: `c` is its symbol, its
    /// parameters are the export's own as C has them (`handles`), `ret` is what C gets, and
    /// nothing unwinds out of it, the root's `Panic` and `Fatal` ending the process.
    pub(super) fn root_entry(
        &mut self,
        main: &FnDecl,
        main_sym: &str,
        caps: &[CapId],
        ret: MirTy,
        c: Option<&str>,
    ) -> Res<String> {
        let sym = match c {
            Some(c) => c.to_string(),
            None => self.fresh_sym("root"),
        };
        let env = UnitEnv {
            at: main.span,
            ..UnitEnv::default()
        };
        let params = match c {
            Some(_) => (main.params.iter())
                .map(|p| self.c_param(&p.ty, p.ty_span))
                .collect::<Res<Vec<_>>>()?,
            None => Vec::new(),
        };
        let shape = FnShape::fallible_if(c.is_none());
        let mut fb = FnBuilder::for_unit(self, sym.clone(), ret, shape, env);
        let params: Vec<Operand> = (params.into_iter())
            .map(|t| Operand::local(fb.add_param(t), t))
            .collect();
        let mut args = Vec::with_capacity(caps.len() + params.len());
        let mut installed = Vec::new();
        for cid in caps {
            let param = match c {
                Some(_) => Operand::NullPtr,
                None => Operand::local(fb.add_param(MirTy::Ptr), MirTy::Ptr),
            };
            let CapId::User(inst) = cid else {
                args.push(param);
                continue;
            };
            let hdecl = (fb.cx.idx.handler(&inst.handler))
                .ok_or_else(|| format!("unknown handler `{}`", inst.handler))?;
            let frame = fb.cx.handler_frame(hdecl, &inst.targs, inst.ans)?;
            let frame_loc = fb.new_local(MirTy::Struct(frame));
            let frame_ptr = fb.temp_local(
                MirTy::Ptr,
                Rvalue::AddrOf(Place::local(frame_loc, MirTy::Struct(frame))),
            );
            for cp in &hdecl.caps {
                let at = fb.frame_field_place(frame_ptr, frame, HField::Cap(&cp.name))?;
                fb.assign(at, Rvalue::Use(Operand::NullPtr));
            }
            fb.note_par_handler(hdecl, frame);
            args.push(Operand::local(frame_ptr, MirTy::Ptr));
            installed.push((hdecl, inst, frame_ptr));
        }
        let (given, lent) = match c {
            Some(c) => fb.taken_from_c(main, c, params)?,
            None => (Vec::new(), Vec::new()),
        };
        args.extend(given);
        let answer = fb.cx.mir_ty(&main.ret, main.ret_span)?;
        let (dst, unw) = fb.call_fallible(answer, Callee::Fn(main_sym.to_string()), args);
        // Innermost first, as nested `with`s end; `main`'s unwind runs them too.
        for (hdecl, inst, frame_ptr) in installed.into_iter().rev() {
            let Some(fin) = &hdecl.finally else { continue };
            let fin_sym = fb.build_finally_fn(hdecl, inst, fin)?;
            let at = vec![Operand::local(frame_ptr, MirTy::Ptr)];
            let (_, fin_unw) = fb.call_fallible(MirTy::Unit, Callee::Fn(fin_sym), at);
            let (aborted, done) = (fb.new_block(), fb.new_block());
            fb.branch_cold(Operand::local(fin_unw, MirTy::Ptr), aborted, done);
            fb.cur = Some(aborted);
            fb.assign(
                Place::local(unw, MirTy::Ptr),
                Rvalue::Use(Operand::local(fin_unw, MirTy::Ptr)),
            );
            fb.terminate(Terminator::Goto(done));
            fb.cur = Some(done);
        }
        fb.check_unw(unw)?;
        fb.give_back(lent);
        let answer = match c.and_then(|_| fb.cx.idx.handed(&main.ret)) {
            Some(_) => fb.given_to_c(dst, &main.ret, main.ret_span)?,
            None => Operand::local(dst, ret),
        };
        fb.emit_return_ok(answer);
        let f = fb.finish();
        self.push_fn(f);
        Ok(sym)
    }
}

impl<'c, 'a, 'p> FnBuilder<'c, 'a, 'p> {
    /// Runs user handler `inst`'s clause for root op `op` (`ALLOC_OP`, `FREE_OP`, `RESIZE_OP`,
    /// `PANIC_OP`) on arguments `args`, through its frame `frame_ptr`.
    pub(super) fn invoke_user_op(
        &mut self,
        inst: &Inst,
        op: &str,
        frame_ptr: Operand,
        args: Vec<Operand>,
        span: Span,
    ) -> Res<Option<Operand>> {
        let handler = &inst.handler;
        let hdecl =
            (self.cx.idx.handler(handler)).ok_or_else(|| format!("unknown handler `{handler}`"))?;
        let cl = (self.cx.clause_of(hdecl, op))
            .ok_or_else(|| format!("handler `{handler}` has no `{op}` clause"))?;
        let (op_decl, _, op_ret) = (self.cx.op_subst_for(&hdecl.effect, &[], op))
            .ok_or_else(|| format!("no `{}.{op}`", hdecl.effect))?;
        self.invoke_user_clause(
            hdecl,
            inst,
            cl,
            op_decl,
            &op_ret,
            frame_ptr,
            args,
            span,
            &[],
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn invoke_user_clause(
        &mut self,
        hdecl: &'p HandlerDecl,
        inst: &Inst,
        cl: &'p Clause,
        op_decl: &'p crate::syntax::OpDecl,
        op_ret: &Ty,
        frame_ptr: Operand,
        arg_ops: Vec<Operand>,
        span: Span,
        closures: &[(usize, String, Vec<usize>)],
    ) -> Res<Option<Operand>> {
        match self.cx.kinds.kind(cl) {
            Kind::Tail | Kind::Fallible => {
                let sym = self.cx.instantiate_clause_spec(
                    hdecl,
                    inst,
                    cl,
                    op_ret,
                    op_decl.ret_span,
                    closures,
                )?;
                let mut call_args = vec![frame_ptr];
                call_args.extend(arg_ops);
                let rmty = self.cx.mir_ty(op_ret, span)?;
                let callee = Callee::Fn(sym);
                let (dst, unw) = self.call_fallible(rmty, callee, call_args);
                self.check_unw(unw)?;
                if *op_ret == Ty::Never {
                    self.emit_unreachable();
                    return Ok(None);
                }
                Ok(Some(Operand::local(dst, rmty)))
            }
            Kind::Terminal => {
                let sym =
                    (self.cx).instantiate_clause(hdecl, inst, cl, &Ty::Unit, op_decl.ret_span)?;
                let mut call_args = vec![frame_ptr];
                call_args.extend(arg_ops);
                self.call_fallible(MirTy::Unit, Callee::Fn(sym), call_args);
                self.emit_unreachable();
                Ok(None)
            }
            Kind::Raise => {
                let frame_sname = self.cx.handler_frame(hdecl, &inst.targs, inst.ans)?;
                let ptr_loc = self.temp_local(MirTy::Ptr, Rvalue::Use(frame_ptr));
                for (i, op) in arg_ops.into_iter().enumerate() {
                    let f = HField::Raise(&cl.op, i);
                    let fplace = self.frame_field_place(ptr_loc, frame_sname, f)?;
                    self.assign(fplace, Rvalue::Use(op));
                }
                if tags_unwinds(hdecl) {
                    let n = self.op_number(hdecl, &cl.op)?;
                    let tag = self.frame_field_place(ptr_loc, frame_sname, HField::Raised)?;
                    self.assign(tag, Rvalue::Use(Operand::Int(n)));
                }
                self.check_unw(ptr_loc)?;
                self.emit_unreachable();
                Ok(None)
            }
            Kind::Linear | Kind::Once => Err(outside(
                format_args!("`{}` clause run without its suspension", cl.kind),
                cl.span,
            )),
        }
    }

    /// A struct glue's body: its `drop` block, then, on each path, the glue of each field still
    /// in `self`.
    fn struct_glue_body(
        &mut self,
        s: &'p StructDecl,
        self_lid: LocalId,
        mname: LayoutId,
        targs: &[Ty],
        home: Option<String>,
    ) -> Res<()> {
        self.enter_glue(self_lid, s, targs.to_vec(), home.clone());
        // A type the `drop` block writes with `home` (a local's, a closure parameter's) names
        // the value's home.
        if let Some(h) = &home {
            self.reg_subst
                .insert(crate::syntax::HOME.to_string(), h.clone());
            // An owned struct's owner field owns its home (R-Home clause 15): what its glue
            // reaches `home`'s storage through until that field's own destruction.
            let owner = s.fields.iter().enumerate().find_map(|(fi, f)| match f.ty {
                Ty::Owner(class, ..) => Some((fi, class)),
                _ => None,
            });
            if let Some((fi, class)) = owner {
                let place = self.struct_ptr_field(self_lid, mname, fi);
                match class {
                    RegionClass::Pool => self.pool_places.insert(h.clone(), place),
                    RegionClass::Arena => self.arena_places.insert(h.clone(), place),
                    RegionClass::Tracked => None,
                };
            }
        }
        let ret_dst = self.new_local(MirTy::Unit);
        let ret_bb = self.new_block();
        self.ret_exit = Some(RetTarget {
            dst: ret_dst,
            ty: Ty::Unit,
            mty: MirTy::Unit,
            exit_bb: ret_bb,
            reach: false,
            terminal: false,
        });
        if let Some(d) = &s.drop {
            let res = self.lower_block(&d.body, Some(&Ty::Unit))?;
            let ret_reach = self.ret_exit.as_ref().is_some_and(|r| r.reach);
            if res.is_some() && self.cur.is_some() {
                self.terminate(Terminator::Goto(ret_bb));
            } else if !ret_reach {
                self.emit_unreachable();
                self.cur = Some(ret_bb);
                self.emit_unreachable();
                return Ok(());
            }
            self.cur = Some(ret_bb);
        } else {
            self.cur = Some(ret_bb);
            self.emit_unreachable();
            self.cur = Some(BlockId(0));
        }
        // The fields' glue resolves as the destroy site did, not in the `drop` block's scope:
        // what the site passed (`extra_cap`s) comes before the block's own capabilities, which
        // `instantiate_glue` bound last. One of those serves a field's glue only where none of
        // the site's does, being then the site's innermost of its region (decision 7298).
        if let Some(d) = &s.drop {
            self.cap_scopes[0].rotate_right(d.caps.len());
        }
        self.glue_fields = true;
        for (fi, f) in s.fields.iter().enumerate() {
            let at = self.field_at(&f.name, ret_bb);
            let fty = homed(&f.ty, home.as_deref()).subst_ty(&self.ty_subst);
            if matches!(at, FieldAt::Moved) || !self.destroy_runs(&fty, None) {
                continue;
            }
            let next = match at {
                FieldAt::Either(flag) => {
                    let (held, next) = (self.new_block(), self.new_block());
                    self.branch(Operand::local(flag, MirTy::Bool), next, held);
                    self.cur = Some(held);
                    Some(next)
                }
                _ => None,
            };
            let fplace = self.struct_ptr_field(self_lid, mname, fi);
            let mty = self.cx.mir_ty(&fty, f.ty_span)?;
            let tmp = self.temp_local(mty, Rvalue::Use(Operand::Place(fplace)));
            self.emit_destroy_value(tmp, &fty, None, f.ty_span)?;
            if let Some(next) = next {
                self.terminate(Terminator::Goto(next));
                self.cur = Some(next);
            }
        }
        self.emit_return_ok(Operand::Unit);
        Ok(())
    }

    /// An enum glue's body: the glue of its variant's payload fields.
    fn enum_glue_body(
        &mut self,
        e: &'p EnumDecl,
        self_lid: LocalId,
        e_id: LayoutId,
        home: Option<&str>,
    ) -> Res<()> {
        // Its payloads' glue resolves as the destroy site did.
        self.glue_fields = true;
        let whole = Place::deref(self_lid, MirTy::Struct(e_id));
        let tag = self.read_tag(whole, e_id);
        let done_bb = self.new_block();
        let mut targets = Vec::new();
        let mut arm_bbs = Vec::new();
        for (vidx, v) in e.variants.iter().enumerate() {
            let has_work = v
                .fields
                .iter()
                .any(|(ft, _)| self.destroy_runs(&homed(ft, home).subst_ty(&self.ty_subst), None));
            if has_work {
                let bb = self.new_block();
                let row = &self.cx.layouts[e_id];
                targets.push((row.tag_case(&row.variants()[vidx]), bb));
                arm_bbs.push((v, bb));
            }
        }
        self.terminate(Terminator::Switch {
            discr: tag,
            targets,
            otherwise: done_bb,
        });
        for (v, bb) in arm_bbs {
            self.cur = Some(bb);
            let vlayout = (self.cx.variant_layout(e_id, &v.name))
                .ok_or_else(|| format!("unknown variant `{}`", v.name))?
                .clone();
            for (i, (ft, fspan)) in v.fields.iter().enumerate() {
                if self.cur.is_none() {
                    break;
                }
                let fty = homed(ft, home).subst_ty(&self.ty_subst);
                if self.destroy_runs(&fty, None) {
                    let (off, fmty) = vlayout.fields[i];
                    let fplace = Place::deref(self_lid, MirTy::Struct(e_id))
                        .project(PlaceElem::EnumPayload(off, fmty));
                    let tmp = self.temp_local(fmty, Rvalue::Use(Operand::Place(fplace)));
                    self.emit_destroy_value(tmp, &fty, None, *fspan)?;
                }
            }
            if self.cur.is_some() {
                self.terminate(Terminator::Goto(done_bb));
            }
        }
        self.cur = Some(done_bb);
        self.emit_return_ok(Operand::Unit);
        Ok(())
    }

    /// The guards of a task's `move(…)` list, first entry first, each as an `on_abort` guard
    /// runs; the scope's end then releases the owners they left (R-Held clause 9).
    fn lower_start_guards(&mut self, moves: &'p [Moved]) -> Res<()> {
        for m in moves {
            match &m.guard {
                Some(Guard::Block(b)) => {
                    let _ = self.lower_block(b, Some(&Ty::Unit))?;
                }
                Some(Guard::Canonical(v, at)) => self.run_canonical_guard(v, *at)?,
                None => {}
            }
        }
        if self.cur.is_some() {
            self.leave_scopes(0, Leaving::Exit)?;
            self.emit_return_ok(Operand::Unit);
        }
        Ok(())
    }
}

/// A pending generation check of the handle `handle` in pool `pool`, whose node pointer goes
/// to `ptr`; a stale handle panics through `cap` (`FnBuilder::gen_checks`).
struct GenCheck {
    cap: (CapId, Operand),
    pool: Operand,
    handle: Operand,
    ptr: LocalId,
    span: Span,
}

#[derive(Clone)]
struct VarBinding {
    local: LocalId,
    ty: Ty,
    region_id: Option<String>,
    closure: Option<ClosureInfo>,
    /// True if `local` holds a `MirTy::Ptr` to an outer local (captured by reference in a closure).
    by_ref: bool,
    /// Its scope's end releases an arena (`LowerCtx::drops_arena`), whole or, of storage that
    /// starts uninitialised, in a field: it is its own, not by reference.
    drops: bool,
}

#[derive(Clone)]
struct CapBinding {
    id: CapId,
    ptr: Operand,
    /// Bound outside a `shield` this code runs inside: its suspensions cannot be cancelled.
    shielded: bool,
    /// Not passed to this function (`FnBuilder::prune_caps`): no lookup that takes a pointer
    /// reaches it here, and `ptr` is null. Kept for what reads the capabilities in scope
    /// (`suspends_past`, `owner_frees`, `note_par_handler`, `region_of`).
    pruned: bool,
    /// A binding in scope wherever this one is, bound after it, has its effect and region, so
    /// every lookup by effect or region finds that one first (`FnBuilder::prune_caps`).
    hidden: bool,
}

impl CapBinding {
    /// The binding a lookup that takes its pointer found: never a pruned one, which a later
    /// binding of its effect and region hides from every lookup but one by its name.
    fn reached(&self) -> &CapBinding {
        assert!(
            !self.pruned,
            "capability `{:?}` was looked up where its `with` body was not passed it",
            self.id
        );
        self
    }
}

#[derive(Clone)]
struct ClosureInfo {
    func: String,
    /// The literal's environment in this function; `None` in an instance specialised to it,
    /// where the environment is the closure value's own.
    env_local: Option<LocalId>,
    /// The literal may suspend: calls of it are direct and step it (decision 355).
    suspends: bool,
    /// The literal is built per direct call (`LowerCtx::closure_templates`); `func` is then a
    /// stub that no call reaches or its function under the root's handlers.
    template: Option<usize>,
    /// Per captured capability whose handler suspends (its index among the literal's captured
    /// capabilities), whether a `shield` lies between its `with` and where this value is: a
    /// call of it here runs the literal's function for those (`FnBuilder::closure_call_fn`).
    shields: Vec<(usize, bool)>,
}

impl ClosureInfo {
    /// The suspending captures a `shield` covers here.
    fn shielded(&self) -> Vec<usize> {
        (self.shields.iter())
            .filter(|(_, s)| *s)
            .map(|(i, _)| *i)
            .collect()
    }
}

/// A lowered expression: its value (`None` when control does not get past it), its type, and,
/// when it is a region owner or a closure literal, its region identity or closure.
struct Lowered {
    op: Option<Operand>,
    ty: Ty,
    region_id: Option<String>,
    closure: Option<ClosureInfo>,
}

impl Lowered {
    /// A value that is no region owner and no closure literal; where there is none, control
    /// does not get past the expression, whose type is then every type's (W-Type), so an arm
    /// that is one leaves the type to the others.
    fn of(op: Option<Operand>, ty: Ty) -> Self {
        Lowered {
            ty: if op.is_some() { ty } else { Ty::Never },
            op,
            region_id: None,
            closure: None,
        }
    }
}

type ExprRes = Res<Lowered>;

/// The places of the pool and arena owners in scope, by region (`FnBuilder::owners_mark`).
type OwnerMark = (HashMap<String, Place>, HashMap<String, Place>);

/// What waits while an expression is evaluated, for an unwind or a structured exit out of it
/// (`FnBuilder::leave_scopes`).
#[derive(Clone)]
enum UnwindGuard<'p> {
    /// A written `on_abort` guard, which an unwind runs.
    Written(&'p Guard),
    /// The value a `new` or `rc` allocates for, which an unwind destroys (R-Edge clause 11).
    Destroy(LocalId, Ty, Span),
    /// A reflected literal's evaluated field (W-FieldLoop clause 5), which either destroys.
    Field(LocalId, Ty, Span),
    /// The evaluated operands of an operand list that own an arena or hold one, in the order
    /// evaluated, which either drops.
    Operands(Vec<(Place, Ty)>),
}

#[derive(Clone)]
struct LoopTarget {
    label: Option<String>,
    hdr_bb: BlockId,
    exit_bb: BlockId,
    dst: LocalId,
    ty: Ty,
    mty: MirTy,
    has_break: bool,
    /// A `continue` reaches `hdr_bb` (a field loop's next copy).
    has_continue: bool,
    scope_depth: usize,
}
#[derive(Clone)]
struct RetTarget {
    dst: LocalId,
    ty: Ty,
    mty: MirTy,
    exit_bb: BlockId,
    reach: bool,
    terminal: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum ExitTargetKey {
    Return,
    Break(usize),
    Continue(usize),
}

#[derive(Clone)]
struct WithExitSlot {
    key: ExitTargetKey,
    code: i64,
    ty: Ty,
    mty: MirTy,
    param_local: Option<LocalId>,
    caller_local: Option<LocalId>,
}

/// A `comptime for` or `comptime match` binder (W-FieldLoop): a variant of the reflected
/// type `of`, or field `field` of it.
#[derive(Clone)]
struct ReflBind {
    of: Rc<Ty>,
    variant: Rc<crate::check::ReflVariant>,
    field: Option<usize>,
}

/// What stays fixed while one unit of user code is lowered, given when its builder is made
/// (`FnBuilder::for_unit`): where the unit is, the scope its templated closure literals key on
/// (`None`: its own name), the CPU features it is compiled with and its inlining, its type,
/// region and checker-region substitutions, its reflected binders and the capability its frames
/// come from. The default is a synthesised function's, which has none of them.
struct UnitEnv {
    at: Span,
    tmpl_scope: Option<String>,
    features: u8,
    inline: Inline,
    ty_subst: Vec<(String, Ty)>,
    reg_subst: HashMap<String, String>,
    checker_regions: HashMap<String, String>,
    refl: Vec<(String, ReflBind)>,
    frame_cap: Option<CapId>,
}

impl Default for UnitEnv {
    fn default() -> Self {
        UnitEnv {
            at: Span::default(),
            tmpl_scope: None,
            features: 0,
            inline: Inline::Auto,
            ty_subst: Vec::new(),
            reg_subst: HashMap::new(),
            checker_regions: HashMap::new(),
            refl: Vec::new(),
            frame_cap: None,
        }
    }
}

struct FnBuilder<'c, 'a, 'p> {
    cx: &'c mut LowerCtx<'a, 'p>,
    name: String,
    /// The lowering context a closure literal made here is keyed by (`TemplateKey`): the
    /// instance's, without its callback specialisation (`LowerCtx::template_scope`); a `with`
    /// body's is its unit's; else the function itself.
    tmpl_scope: String,
    params: Vec<MirParam>,
    ret: MirTy,
    shape: FnShape,
    inline: Inline,
    locals: Vec<MirTy>,
    blocks: Vec<BasicBlock>,
    cur: Option<BlockId>,

    scopes: Vec<Vec<(String, VarBinding)>>,
    /// Per variable name, where each of its bindings is in `scopes` (scope, position), the
    /// innermost last: `lookup_var` finds a name without a scan of every binding in scope.
    var_at: HashMap<String, Vec<(usize, usize)>>,
    cap_scopes: Vec<Vec<(Rc<str>, CapBinding)>>,
    arena_places: HashMap<String, Place>,
    pool_places: HashMap<String, Place>,
    /// Each closure environment word that holds a pool's address, by region: made here, or
    /// made by the unit a `with` body is the body of (reached through a pointer the body is
    /// handed). A pool that moves into other storage afterwards (a `with`'s state, a struct's
    /// field) is stored there again, so the closure reads the pool where it now is
    /// (`relocate_pool`, decision 14515).
    pool_envs: Vec<(String, Place)>,
    /// The locals a `pool[c]()` made its pool in, which nothing names once it moves on: a copy
    /// out of one leaves no header to poison (`relocate_pool`).
    pool_temps: HashSet<LocalId>,
    /// The regions whose pool has lain in a box or an `Rc` cell here, whose block may be gone
    /// when the pool is found elsewhere: no header of theirs is poisoned.
    pools_boxed: HashSet<String>,
    /// The generation checks of the `*[pa] g` nodes on a store's place, deferred until the
    /// stored value is evaluated (`Some` while lowering an assignment's left side).
    gen_checks: Option<Vec<GenCheck>>,
    /// Box and `Rc` reclaim's `Free` per region, from the destroy site of the glue this
    /// function is (`lookup_reclaim_cap`); `ArenaFree` for a region its owner frees.
    extra_free_caps: BTreeMap<String, (CapId, Operand)>,
    /// A nested glue's `Free[r]` per region, as the destroy site of the glue this function is
    /// resolves it (`lookup_glue_cap`).
    glue_free_caps: BTreeMap<String, (CapId, Operand)>,
    /// Lowering a glue's implicit field destruction, which resolves `free⟨r⟩` and nested
    /// glues' `Free[r]` as the destroy site did (`extra_free_caps`, `glue_free_caps`); the
    /// `drop` block, and closures and `with` bodies in it, resolve lexically.
    glue_fields: bool,
    /// The capabilities of the `destroy[caps]` being lowered: a box's reclaim and a glue's
    /// `Free[r]` take the first serving their region before any in scope (R-DropRow clause 9).
    site_frees: Vec<(CapId, Operand)>,
    ty_subst: Vec<(String, Ty)>,
    reg_subst: HashMap<String, String>,
    /// The region id each region binder the checker named (`a`, `a#2`) has here, so the types
    /// the checker recorded read in this function's terms (`checker_ty`).
    checker_regions: HashMap<String, String>,

    clause_self: Option<(LocalId, LayoutId, &'p HandlerDecl, Option<MirTy>)>,
    drop_self: Option<(LocalId, &'p StructDecl, Vec<Ty>, Option<String>)>,
    /// The flag of each field of `drop_self` the `drop` block moves out or stores (`moved.rs`).
    field_flags: Vec<(String, LocalId)>,
    /// What waits for the code lowered now (innermost last), each with where it is written.
    guards: Vec<(UnwindGuard<'p>, Site)>,
    loops: Vec<LoopTarget>,
    outer_loops: Vec<(Option<String>, Ty, MirTy)>,
    ret_exit: Option<RetTarget>,
    with_exit_slots: Vec<WithExitSlot>,
    /// The local each step of this function stores its cancel flag in, once one is needed.
    cancel_local: Option<LocalId>,
    /// A suspending clause's `resume`s in tail position: they return to the drive loop.
    tail_drives: HashSet<crate::syntax::ExprId>,
    /// The continuation of the tail-resumptive clause this is, run in place (`ClauseKinds`),
    /// and the type it takes: its `resume` is the clause's value.
    in_place: Option<(&'p str, Ty)>,
    /// The `cont` binder of a clause whose perform site reads its value from the runtime
    /// (`submits_device_op`): a `resume` of it hands the value there (`weir_rt_slot_hand`).
    hand_cont: Option<String>,
    /// While the argument of a `held` op parameter is lowered, the body of the closure literal
    /// its value is (`held_literal`): that literal captures its `copy` variables by value
    /// (`capture_closure_env`), not another literal the argument's block holds.
    held_capture: Option<crate::syntax::BlockId>,
    /// Lowering a clause body (not `finally`), whose own frame is live across a non-tail drive.
    in_clause: bool,
    /// Lowering a clause body as run in a drive a `shield` encloses (`HandlerInst::in_shield`).
    in_shield: bool,
    /// Lowering a covered clause body (`HandlerInst::covered`) up to where it drives its own
    /// continuation, this one, on: the capabilities it is covered in, by scope and place.
    covered: Option<(&'p str, Vec<(usize, usize)>)>,
    /// That clause suspends its performer, whose `HField::Shield` is then its perform's.
    clause_suspends: bool,
    /// The suspending handler installation whose clauses or `finally` this code is in.
    drive_site: Option<String>,
    /// This is a `par` branch's function: a `slot_next` that must wait yields to the next branch.
    par_branch: bool,
    /// The `comptime for` binders in scope, innermost last.
    refl: Vec<(String, ReflBind)>,
    /// The capability this unit's frames come from on a suspending recursion (R-FrameAlloc
    /// clauses 5, 6, 8), which its `with` bodies, as its own code, take theirs from too.
    frame_cap: Option<CapId>,
    /// How many leading capability bindings in scope this function was passed by the `with`
    /// it is the body of, with their `hidden` flags as there (`FnBuilder::prune_caps`).
    inherited_caps: usize,
    /// The `shield`s open at this point of this function's own code, by the scope of their body.
    shields: Vec<usize>,
    /// The source position of the code lowered now: the innermost expression with a span.
    at: Span,
    /// Lowering an entailed site's own code under `WEIR_KEEP_ELIDED=1` (`lower_entailed`): its
    /// checks' failures abort naming the site instead of panicking.
    elided: bool,
    /// Per block, the position its last `Loc` set, so a statement records one only on a change.
    block_at: Vec<Option<Span>>,
    /// The CPU features the function is compiled with (`MirFn::features`): those of the
    /// capabilities its instance was given, and a `with` body's its installer's and the
    /// installed capability's.
    features: u8,
}
impl<'c, 'a, 'p> FnBuilder<'c, 'a, 'p> {
    fn check_unw(&mut self, unw: LocalId) -> Res<()> {
        let ok_bb = self.new_block();
        let err_bb = self.new_block();
        let unw_op = Operand::local(unw, MirTy::Ptr);
        self.branch_cold(unw_op.clone(), err_bb, ok_bb);

        self.cur = Some(err_bb);
        self.leave_scopes(0, Leaving::Unwind)?;
        self.emit_return_err(unw_op);

        self.cur = Some(ok_bb);
        Ok(())
    }

    /// The canonical consumer of `var` run as its guard, written at `span`: the call the
    /// shorthand stands for, whose type arguments and capabilities `var`'s type and the scope
    /// give, and whose argument moves `var` as any call's does (R-Canonical).
    fn run_canonical_guard(&mut self, var: &str, span: Span) -> Res<()> {
        let Lowered {
            op: Some(arg),
            ty,
            region_id,
            ..
        } = self.lower_var(var, false, span)?
        else {
            return Ok(());
        };
        let (sname, stargs) = match &ty {
            Ty::Named(n, _, args) => (n.as_str(), args.as_slice()),
            other => return Err(format!("`{other}` has no canonical consumer").into()),
        };
        let sdecl = self
            .cx
            .idx
            .struct_decl(sname)
            .ok_or_else(|| format!("unknown struct `{sname}`"))?;
        let cname = sdecl
            .on_abort
            .as_deref()
            .ok_or_else(|| format!("`{sname}` has no canonical consumer"))?;
        let fdecl = self
            .cx
            .idx
            .fn_decl(cname)
            .ok_or_else(|| format!("unknown canonical consumer `{cname}`"))?;

        let sub = subst_for(&fdecl.tparams, stargs);
        let mut given = Given::default();
        for (i, cp) in fdecl.caps.iter().enumerate() {
            let eff = EffectKey::param(self.cx.idx, cp, &sub);
            let cb = (self.lookup_cap_by_effect(&eff)).ok_or_else(|| {
                outside(format_args!("no `{eff}` capability for `{cname}`"), span)
            })?;
            if cb.shielded && self.cx.cap_suspends(&cb.id) {
                given.shielded.push(i);
            }
            given.caps.push((cb.id, cb.ptr));
        }
        given.args.push((arg, ty.clone(), region_id));
        self.call_fn(fdecl, stargs, given, false, span).map(drop)
    }
}

/// `t` through every borrow.
fn under_borrows(mut t: &Ty) -> &Ty {
    while let Ty::Borrow(_, inner, _) = t {
        t = inner;
    }
    t
}

/// The variable an owner operand or argument `e` reaches through borrows and derefs (`a`, `&a`,
/// `*m`, `&*m`, `**m`): each keeps the owner `e`'s type is or borrows, so its brand is the
/// variable's region (R-Home clause 6).
fn owner_var(mut e: &Expr) -> Option<&str> {
    loop {
        match &e.kind {
            ExprKind::Var(x) => return Some(x),
            ExprKind::Borrow(_, b) | ExprKind::Deref(b, _) => e = b,
            _ => return None,
        }
    }
}

/// `ty` with a struct's own region `home` instantiated to `home`, when given.
fn homed<'t>(ty: &'t Ty, home: Option<&str>) -> std::borrow::Cow<'t, Ty> {
    match home {
        Some(h) => std::borrow::Cow::Owned(ty.subst_region(crate::syntax::HOME, h)),
        None => std::borrow::Cow::Borrowed(ty),
    }
}
