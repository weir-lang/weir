//! Lowering (surface.md §3–§8, §10, §11): name and capability resolution, local type inference,
//! and Core W emission. Every emitted node's span is the origin of the surface construct it
//! comes from; every emitted expression gets an id unique in its item and its type in
//! `Lowered::types`.

mod assoc;
mod base;
mod caps;
mod closure;
mod env;
mod expr;
mod generic;
mod infer;
mod items;
mod ity;
mod pattern;
mod rows;
#[cfg(test)]
mod tests;
mod ty;
mod unused;

pub use base::KeptBase;
pub(crate) use base::{StdBase, StdKey};
pub use closure::{STRUCT as CLOSURE_STRUCT, literal_rows};
pub(crate) use env::Made;
pub use expr::builtin_methods;
#[cfg(test)]
pub(crate) use expr::route::VIEW_METHODS;
pub(super) use expr::route::byte_method;
pub(crate) use expr::route::{Kind as RouteKind, ROUTES, Route};
pub(super) use infer::needs_homed_let_annotation;
pub(crate) use items::Lowering;
pub(super) use items::trigger;
pub(crate) use unused::Bits;

use std::collections::HashSet;

use super::nav::Nav;
use super::{ExprTypes, Names, SourceFile, SurfaceError, ast};
use crate::syntax::{ExprId, FileId, ItemId, Program, SourceMap, Span};

/// The prelude with a surface program's Core W items after it, before implicit drops.
pub struct Lowered {
    pub program: Program,
    pub types: ExprTypes,
    /// Each lowered item with the span of the surface item it comes from, in `ItemId` order.
    pub origins: Vec<(ItemId, Span)>,
    /// The `return`s a `?` on a `Result` makes, by id: error exits (surface.md §9.3).
    pub try_exits: HashSet<ExprId>,
    /// The leading items of each list whose implicit drops are elaborated: std's, when the
    /// program was lowered over std's lowering (`StdBase`); none otherwise.
    pub elaborated: Prefix,
}

/// How many leading entries of each of a program's item lists something holds of: those an
/// earlier set of files lowered (`items::Lowering`), which a later set's passes leave alone, or
/// those whose implicit drops are elaborated (`Lowered::elaborated`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Prefix {
    pub bounds: usize,
    pub enums: usize,
    pub effects: usize,
    pub canons: usize,
    pub structs: usize,
    pub fns: usize,
    pub externs: usize,
    pub handlers: usize,
    pub consts: usize,
}

impl Prefix {
    /// Every entry of `prog`'s lists.
    pub fn of(prog: &Program) -> Prefix {
        Prefix {
            bounds: prog.limits.len(),
            enums: prog.enums.len(),
            effects: prog.effects.len(),
            canons: prog.canons.len(),
            structs: prog.structs.len(),
            fns: prog.fns.len(),
            externs: prog.externs.len(),
            handlers: prog.handlers.len(),
            consts: prog.consts.len(),
        }
    }
}

/// A lowering that reported errors: them, and the program it lowered regardless, each failed
/// body's expressions typed as far as inference settled them (`surface::PartialTypes`).
pub struct Failed {
    pub errors: Vec<SurfaceError>,
    pub lowered: Lowered,
    /// The items whose bodies reported an error (`Output::failed_bodies`).
    pub failed_bodies: Vec<ItemId>,
}

/// What the item lowerings write as they go, which becomes `Lowered`: the Core W program and
/// its expressions' types, the error exits a `?` made, the items closure literals elaborated
/// to, which `lower_program` anchors at the item each literal is written in, and the instances
/// of effect-generic handlers the bodies installed, whose handlers it lowers last.
pub struct Output {
    pub prog: Program,
    pub types: ExprTypes,
    pub try_exits: HashSet<ExprId>,
    pub closures: Vec<closure::Items>,
    pub instances: Vec<env::Instance>,
    /// Each item whose body reported an error, its types `InferTable::zonk_partial`'s.
    pub failed_bodies: Vec<ItemId>,
}

/// What a rejected program's lowering leaves out (surface.md §1 "Errors of every phase"): the
/// functions lowered without their bodies, by their bodies' spans, named in `Program::absent`;
/// and the names of the items removed from the files, which a type may not name.
#[derive(Default)]
pub struct LeftOut {
    pub absent: HashSet<Span>,
    pub removed: HashSet<String>,
}
/// The committed entries of the functions headers declare (surface.md §11 "Headers"), by file
/// and Core W name, borrowed from the program's `Committed` interfaces: a header's are read the
/// first time one of its functions is asked for (`Committed::entries`).
#[derive(Default)]
pub(crate) struct Opaque<'c> {
    headers: Vec<&'c super::Committed>,
}

impl<'c> Opaque<'c> {
    /// The entries of the files of `committed` read as headers.
    pub(crate) fn new(committed: &'c [super::Committed]) -> Self {
        let headers = committed.iter().filter(|c| c.header).collect();
        Opaque { headers }
    }

    /// The committed entry of function `core` of file `file`, when `file` is a header: its
    /// header and lines.
    pub(crate) fn get(&self, file: FileId, core: &str) -> Option<&'c (String, Vec<String>)> {
        let c: &'c super::Committed = self.headers.iter().find(|c| c.file == file)?;
        c.entries().get(core)
    }
}

/// Which of std's items a lowering emits (surface.md §11 "What a program elaborates of std").
#[derive(Clone, Copy)]
pub(crate) enum Std<'w> {
    /// Every item of every loaded module, as a std module checked on its own and the commands
    /// listing std's items need; a header's functions only where called (§11 "Headers").
    Whole,
    /// The items the files outside std reach (decisions 11040, 11180), which write `written`:
    /// of std only what their names reach is declared, and of that only what their Core W
    /// reaches is lowered; the rest is left out, named in `Program::unreached`.
    Reached(&'w super::lazy::Written),
}

/// Lowers every file of one program (the root module first; their texts are in `sources`)
/// against the Core W prelude, without what `left_out` says, and of std what `std` says. The
/// navigation index, the Core W name of each surface item and the warnings (design decision 91;
/// those of `unused` over the code of the files `judged` lists) are returned even when lowering
/// fails, so its errors name items as the author writes them.
#[allow(clippy::too_many_arguments)]
pub(crate) fn lower(
    source_files: &[SourceFile],
    sources: &SourceMap,
    files: &[ast::File],
    prelude: Program,
    opaque: &Opaque,
    left_out: &LeftOut,
    std: Std<'_>,
    judged: &[FileId],
) -> (Nav, Names, Vec<SurfaceError>, Result<Lowered, Failed>) {
    items::lower_program(
        source_files,
        sources,
        files,
        prelude,
        opaque,
        left_out,
        std,
        judged,
    )
}
