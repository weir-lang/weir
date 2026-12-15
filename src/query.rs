//! `weir query`: one fact of a program's check about one item or one position (design §9
//! "Query CLI"), read from what `Analysis` computes: the interfaces and summaries of its
//! `Report`, the explain probe's expression types, and the `Index`.

use std::cmp::Reverse;

use crate::Analysis;
use crate::check::{
    Diag, Explanation, InterfaceItem, InterfacePart, ItemInterface, TypedExpr, Watch,
};
use crate::surface::nav::Target as NavTarget;
use crate::surface::{ItemPath, Loader, Values, value_rank};
use crate::syntax::{
    self, FileId, ItemRef, LeftOut, Loc, SourceMap, Span, SurfaceTy, SurfaceTyPartial, Ty, rename,
};

/// What a query is about: an item, by the path the program's author wrote (`f`, `m::f`,
/// `T::m`; surface.md §10–§11), or a position `line:col` in the user file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Target {
    Item(ItemPath),
    Pos(Loc),
}

impl Target {
    pub fn parse(s: &str) -> Result<Target, String> {
        let num = |n: &str| n.parse::<u32>().ok().filter(|&n| n > 0);
        if let Some((l, c)) = s.split_once(':')
            && let (Some(line), Some(col)) = (num(l), num(c))
        {
            return Ok(Target::Pos(Loc { line, col }));
        }
        (ItemPath::parse(s).map(Target::Item)).ok_or(format!(
            "`{s}` is neither an item path nor a position `line:col`"
        ))
    }
}

/// A fact the check states about an item.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ItemQuery {
    /// A function's capability parameters with their bounds (declared for `pub`, inferred
    /// otherwise; R-Bound).
    Row,
    /// Each callback parameter's envelope.
    Envelope,
    /// A function's summary facts.
    Summary,
    /// The item's `weir interface` block.
    Interface,
    /// A function's residual row (R-Residual).
    Residual,
}

/// One `weir query`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Query {
    /// The type of the innermost expression at a position.
    Type(Loc),
    /// Every call of a function.
    Callers(ItemPath),
    Item(ItemQuery, ItemPath),
}

impl Query {
    /// `weir query <kind> <target>`.
    pub fn parse(kind: &str, target: &str) -> Result<Query, String> {
        let item = |q: fn(ItemPath) -> Query| match Target::parse(target)? {
            Target::Item(p) => Ok(q(p)),
            Target::Pos(p) => Err(format!("`{kind}` takes an item path, not `{p}`")),
        };
        match kind {
            "type" => match Target::parse(target)? {
                Target::Pos(p) => Ok(Query::Type(p)),
                Target::Item(p) => Err(format!("`type` takes a position `line:col`, not `{p}`")),
            },
            "callers" => item(Query::Callers),
            "row" => item(|p| Query::Item(ItemQuery::Row, p)),
            "envelope" => item(|p| Query::Item(ItemQuery::Envelope, p)),
            "summary" => item(|p| Query::Item(ItemQuery::Summary, p)),
            "interface" => item(|p| Query::Item(ItemQuery::Interface, p)),
            "residual" => item(|p| Query::Item(ItemQuery::Residual, p)),
            other => Err(format!("unknown query `{other}`")),
        }
    }
}

/// Why a query has no answer.
#[derive(Debug)]
pub enum Refusal<'a> {
    /// The program has diagnostics, and the query reads its check's interfaces or summaries.
    Diagnostics(&'a [Diag]),
    /// The target names no item or expression the query applies to.
    Unknown(String),
}

/// The answer to `q` about `an`'s program, which parsed, as `weir query` prints it. `type` and
/// `callers` answer for any program that parses; the others read the check's interfaces and
/// summaries, which a program with diagnostics does not have. Item names read as the program's
/// author writes them (`syntax::rename`), as in diagnostics. `an` is a whole-std load
/// (`assert_whole`).
pub fn answer<'a>(an: &'a Analysis, q: &Query) -> Result<String, Refusal<'a>> {
    assert_whole(an);
    let (q, path) = match q {
        Query::Type(pos) => return type_at(an, *pos),
        Query::Callers(path) => return callers(an, path),
        Query::Item(q, path) => (*q, path),
    };
    let core = core_name(an, path).ok_or_else(|| no_item(path))?;
    let r = an.report().expect("parsed");
    if !r.diags.is_empty() {
        return Err(Refusal::Diagnostics(&r.diags));
    }
    let iface = (r.interfaces(an.program().expect("parsed")).iter())
        .find(|i| i.item.name() == core)
        .ok_or_else(|| no_item(path))?;
    let parts = |keep: &[InterfacePart]| lines(iface, keep);
    let text = match (q, &iface.item) {
        (ItemQuery::Interface, _) => iface.to_string(),
        (ItemQuery::Summary, InterfaceItem::Handler(_)) => parts(&[InterfacePart::Handler]),
        (_, InterfaceItem::Handler(_) | InterfaceItem::Drop(_) | InterfaceItem::Const(_)) => {
            return Err(Refusal::Unknown(format!("`{path}` is not a function")));
        }
        (ItemQuery::Row, InterfaceItem::Fn(_)) => parts(&[InterfacePart::Bound]),
        (ItemQuery::Envelope, InterfaceItem::Fn(_)) => parts(&[InterfacePart::Callback]),
        (ItemQuery::Summary, InterfaceItem::Fn(_)) => {
            parts(&[InterfacePart::Fact, InterfacePart::Callback])
        }
        (ItemQuery::Residual, InterfaceItem::Fn(_)) => {
            let row = r.residual(core).ok_or_else(|| no_item(path))?;
            let atoms: Vec<String> = row.iter().map(ToString::to_string).collect();
            format!("{{{}}}\n", atoms.join(", "))
        }
    };
    Ok(rename(an.sources(), iface.decl, &text).into_owned())
}

/// `iface` as the program's author reads it: its Core W item names (`f__m`, `Clock__std__time`)
/// replaced by their surface paths, or by the names its file binds them to where it imports
/// them (`Buf` for `Buf__std__buf`), and its generated capabilities named as messages name them
/// (`syntax::rename`, decisions 1530, 2500). A Core W program's own items keep their names.
fn shown(sm: &SourceMap, iface: &ItemInterface) -> String {
    rename(sm, iface.decl, &iface.to_string()).into_owned()
}

/// What `weir interface` prints: every item of `Analysis::printed_interfaces`, each `shown` at
/// its declaration, separated by blank lines. A committed `.iface` keeps Core W names
/// (`check::render_interface`), which its entries are matched by (decision 2500).
pub fn interfaces(an: &Analysis) -> Result<String, &crate::Failure> {
    let shown: Vec<String> = (an.printed_interfaces()?)
        .map(|i| shown(an.sources(), i))
        .collect();
    Ok(shown.join("\n"))
}

fn no_item(path: &ItemPath) -> Refusal<'static> {
    Refusal::Unknown(format!("no item `{path}`"))
}

/// The interface of the item at `path`, if the program has one and its check printed it. `an`
/// is a whole-std load (`assert_whole`).
pub fn item<'a>(an: &'a Analysis, path: &ItemPath) -> Option<&'a ItemInterface> {
    assert_whole(an);
    let core = core_name(an, path)?;
    (an.interfaces().ok()?.iter()).find(|i| i.item.name() == core)
}

/// Panics unless `an` is a whole-std load (`StdLoad::Whole`): a program its elaboration
/// cut (surface.md §11) lacks the std items, and their uses in std, that an answer about an
/// item reads.
fn assert_whole(an: &Analysis) {
    if let Ok(p) = an.program() {
        assert!(
            p.unreached.is_empty(),
            "internal error: an answer about an item is read from the whole-std load \
             (surface.md §11)"
        );
    }
}

/// The Core W name of the item at `path`: the one elaboration gave it, or for a Core W program
/// the name itself.
fn core_name<'a>(an: &'a Analysis, path: &'a ItemPath) -> Option<&'a str> {
    match an.elaboration() {
        Some(e) => e.names.as_ref()?.core(path),
        None => match path.0.as_slice() {
            [one] => Some(one),
            _ => None,
        },
    }
}

/// `iface`'s lines of parts `keep`, one per line.
fn lines(iface: &ItemInterface, keep: &[InterfacePart]) -> String {
    (iface.lines.iter())
        .filter(|l| keep.contains(&l.part))
        .map(|l| format!("{}\n", l.text))
        .collect()
}

/// The type the check gave the innermost expression containing `pos`, among those starting
/// on its line (the explain probe's records).
fn type_at(an: &Analysis, pos: Loc) -> Result<String, Refusal<'_>> {
    let file = an.entry_file();
    let unknown = || Refusal::Unknown(format!("no expression at {pos}"));
    let offset = (an.sources().text(file))
        .and_then(|t| syntax::offset_at(t, pos))
        .ok_or_else(unknown)?;
    let ty = type_in(an, file, offset).ok_or_else(unknown)?;
    Ok(format!("{ty}\n"))
}

/// The type of the innermost expression containing byte `offset` of user file `file` (a
/// surface entry or module file, or the Core W file), among those starting on its line.
pub fn type_in(an: &Analysis, file: FileId, offset: u32) -> Option<String> {
    let line = syntax::loc_at(an.sources().text(file)?, offset).line;
    expr_type(an, &an.explain_in(file, line).ok()?, file, offset)
}

/// [`type_in`] from `ex`, the explanation of `offset`'s line; its item names read as the
/// program's author writes them (`syntax::rename`).
pub fn expr_type(an: &Analysis, ex: &Explanation, file: FileId, offset: u32) -> Option<String> {
    let sm = an.sources();
    innermost(an, ex, file, offset).map(|e| rename(sm, e.span, &e.ty.to_string()).into_owned())
}

/// The surface values of `an`'s program (`surface::Values`): none for a Core W program.
fn values(an: &Analysis) -> Option<&Values> {
    an.elaboration().map(|e| &e.values)
}

/// `e`'s rank among the expressions sharing its span (`surface::value_rank`).
fn rank(values: Option<&Values>, e: &TypedExpr) -> impl Ord + use<> {
    value_rank(values.is_some_and(|v| v.of(e.id)), e.id, &e.ty)
}

/// The innermost expression of `ex` containing byte `offset` of `file`: of the Core W
/// expressions sharing that span (`x` and the `&mut x` a method call passes), the one
/// `surface::value_rank` puts last, the surface expression's value where lowering marked one.
fn innermost<'e>(
    an: &Analysis,
    ex: &'e Explanation,
    file: FileId,
    offset: u32,
) -> Option<&'e TypedExpr> {
    let sm = an.sources();
    let values = values(an);
    let pos = syntax::loc_at(sm.text(file)?, offset);
    // Reversed, so of one expression two check passes typed, the first typing wins a tie.
    (ex.expr_types().iter().rev())
        .filter(|e| {
            let (f, lo, hi) = sm.range(e.span);
            f == file && lo <= pos && pos < hi && sm.copy_note(e.span).is_none()
        })
        .max_by_key(|e| {
            let (_, lo, hi) = sm.range(e.span);
            (lo, Reverse(hi), rank(values, e))
        })
}

/// `e`'s type as its program's source spells types: a surface program's as the surface writes
/// it (`Box<Int> in r`, `SurfaceTy`), a Core W program's as Core W does; item names as written.
fn written(an: &Analysis, e: &TypedExpr) -> String {
    let ty = match an.elaboration() {
        Some(_) => SurfaceTy(&e.ty).to_string(),
        None => e.ty.to_string(),
    };
    rename(an.sources(), e.span, &ty).into_owned()
}

/// What an editor shows as the type of an expression of user file `file`, spelled as the
/// document's language writes types (`written`): the widest one starting at byte `lo` and ending
/// by `hi`, as a `let`'s initializer or a method call's receiver is, or without `hi` the
/// innermost one holding `lo` among those starting on its line; the check's type, or while the
/// program does not elaborate, the one its inference had settled (`surface::PartialTypes`), `_`
/// where it had settled part of it, `None` where it had settled none (a bare `_` tells nothing,
/// so the caller's own fallback speaks). The outer `None` once `watch` cancels the check of
/// `lo`'s line.
pub fn editor_type(
    an: &Analysis,
    file: FileId,
    lo: u32,
    hi: Option<u32>,
    watch: Option<Watch<'_>>,
) -> Option<Option<String>> {
    let Some(text) = an.sources().text(file) else {
        return Some(None);
    };
    let line = syntax::loc_at(text, lo).line;
    let Ok(ex) = an.explain_watched(file, line, watch)? else {
        let partial = an.elaboration().map(|e| &e.partial);
        let found = partial
            .and_then(|p| match hi {
                Some(hi) => p.of_span(file, lo, hi),
                None => {
                    let before = &text.as_bytes()[..lo as usize];
                    let line_lo = before
                        .iter()
                        .rposition(|&b| b == b'\n')
                        .map_or(0, |i| i + 1);
                    p.at(file, line_lo as u32, lo)
                }
            })
            .filter(|(_, ty)| **ty != Ty::Error);
        let shown =
            |(at, ty)| rename(an.sources(), at, &SurfaceTyPartial(ty).to_string()).into_owned();
        return Some(found.map(shown));
    };
    Some(match hi {
        Some(hi) => spanning_type(an, &ex, file, lo, hi),
        None => innermost(an, &ex, file, lo).map(|e| written(an, e)),
    })
}

/// `editor_type`'s answer with an end, read from an explanation the caller already holds: the
/// type of the widest expression of `ex` that starts at byte `lo` of `file` and ends by `hi`.
pub fn spanning_type(
    an: &Analysis,
    ex: &Explanation,
    file: FileId,
    lo: u32,
    hi: u32,
) -> Option<String> {
    widest(an, ex, file, (lo, hi)).map(|e| written(an, e))
}

/// The widest expression of `ex` that starts at byte `lo` of `file` and ends by `hi`; `ex`
/// explains `lo`'s line. Of the Core W expressions sharing that span (synthesized range bounds
/// `0`/`v.len` beside the slice they bound, the arms of a `?`, a discarded value's implicit
/// drop), the one `surface::value_rank` puts last: the surface expression's value where lowering
/// marked one.
fn widest<'e>(
    an: &Analysis,
    ex: &'e Explanation,
    file: FileId,
    (lo, hi): (u32, u32),
) -> Option<&'e TypedExpr> {
    let sm = an.sources();
    let values = values(an);
    let text = sm.text(file)?;
    let (lo, hi) = (syntax::loc_at(text, lo), syntax::loc_at(text, hi));
    // Reversed, so of one expression two check passes typed, the first typing wins a tie.
    (ex.expr_types().iter().rev())
        .filter(|e| {
            let (f, l, h) = sm.range(e.span);
            f == file && l == lo && h <= hi && sm.copy_note(e.span).is_none()
        })
        .max_by_key(|e| (sm.range(e.span).2, rank(values, e)))
}

/// Every call of the function at `path` in the user's files, `path:line:col`, in file and
/// position order; a call starts at its callee as written.
fn callers<'a>(an: &'a Analysis, path: &ItemPath) -> Result<String, Refusal<'a>> {
    let core = core_name(an, path).ok_or_else(|| no_item(path))?;
    let idx = an.unchecked_index().expect("parsed");
    if idx.fn_decl(core).is_none() && idx.extern_decl(core).is_none() {
        return Err(Refusal::Unknown(format!("`{path}` is not a function")));
    }
    let sm = an.sources();
    let mut at: Vec<(FileId, Loc)> = (idx.call_sites(core).into_iter())
        .filter(|s| s.file != FileId::Prelude)
        .map(|s| {
            let (f, lo, _) = sm.range(s);
            (f, lo)
        })
        .collect();
    at.sort();
    at.dedup();
    Ok((at.into_iter())
        .map(|(f, lo)| format!("{}:{lo}\n", sm.name(f)))
        .collect())
}

// ---------------------------------------------------------------- editor positions

/// The declaration of the identifier at byte `offset` of user file `file`, as the navigation
/// index resolves it (`Analysis::nav`), an item's through an alias of it; `None` for a keyword,
/// a prelude target or no identifier.
pub fn definition(an: &Analysis, file: FileId, offset: u32) -> Option<Span> {
    let nav = an.nav();
    let target = nav.target_at(file, offset)?;
    nav.decl(nav.through_alias(target))
        .or_else(|| nav.decl(target))
}

/// The interface of the user item named by the identifier at byte `offset` of user file
/// `file`, as the program's author reads it (`shown`): a function's, a handler's, or a struct's
/// drop glue. A function read as a header (a std module's; surface.md §11) is not checked
/// here: its committed `.iface` entry, which its callers read, is its interface. `Err` when the
/// item is one the elaboration left out: `hover` asks the whole-std load then.
pub fn interface_at(
    an: &Analysis,
    file: FileId,
    offset: u32,
) -> Result<Option<String>, LeftOut<'_>> {
    let nav = an.nav();
    let Some(NavTarget::Item(name)) = (nav.target_at(file, offset)).map(|t| nav.through_alias(t))
    else {
        return Ok(None);
    };
    let Ok(prog) = an.program() else {
        return Ok(None);
    };
    // A name declared as several kinds resolves in this order; externs, enums, variants, effects
    // and bounds have no interface.
    let rank = |i: &ItemRef| match i {
        ItemRef::Fn(_) => 0,
        ItemRef::Extern(_) => 1,
        ItemRef::Struct(_) => 2,
        ItemRef::Enum(_) | ItemRef::Effect(_) => 3,
        ItemRef::Handler(_) => 4,
        ItemRef::Const(_) => 5,
        ItemRef::Limit(_) | ItemRef::Canon(_) => 6,
    };
    let names = |i: ItemRef| {
        i.name() == Some(name.as_str())
            || matches!(i, ItemRef::Enum(e) if e.variants.iter().any(|v| v.name == *name))
    };
    let found = (prog.items())
        .filter(|&i| i.span().file != FileId::Prelude && names(i))
        .min_by_key(rank);
    let Some(found) = found else {
        prog.unreached.reached(name)?;
        return Ok(None);
    };
    let decl = match found {
        ItemRef::Fn(_) | ItemRef::Struct(_) | ItemRef::Handler(_) | ItemRef::Const(_) => {
            found.span()
        }
        _ => return Ok(None),
    };
    let Ok(r) = an.report() else {
        return Ok(None);
    };
    if let Some(iface) = r.interfaces(prog).iter().find(|i| i.decl == decl) {
        return Ok(Some(shown(an.sources(), iface)));
    }
    let Some(e) = prog.interfaces.entries.get(name).filter(|e| e.opaque) else {
        return Ok(None);
    };
    let text: String = std::iter::once(format!("{}\n", e.header))
        .chain(e.lines.iter().map(|l| format!("  {l}\n")))
        .collect();
    Ok(Some(rename(an.sources(), decl, &text).into_owned()))
}

/// The declaration of the effect named by the identifier at byte `offset` of user file `file`
/// (at its declaration, as a parent, in a row or a bound; any effect, std's and the prelude's
/// too), as the program's author reads it: its type parameters, its parent, its `default`, and
/// each op with its kind and signature, those it includes from its parent first
/// (`print::effect_decl`). `Err` when the effect is one the elaboration left out: `hover` asks
/// the whole-std load then.
pub fn effect_at(an: &Analysis, file: FileId, offset: u32) -> Result<Option<String>, LeftOut<'_>> {
    let nav = an.nav();
    let Some(NavTarget::Item(name)) = (nav.target_at(file, offset)).map(|t| nav.through_alias(t))
    else {
        return Ok(None);
    };
    let Ok(prog) = an.program() else {
        return Ok(None);
    };
    let Some(e) = prog.effects.iter().find(|e| e.name == *name) else {
        prog.unreached.reached(name)?;
        return Ok(None);
    };
    let default = (an.elaboration()).and_then(|el| el.names.as_ref()?.effect_default(&e.name));
    let text = crate::print::effect_decl(e, default);
    Ok(Some(rename(an.sources(), e.span, &text).into_owned()))
}

/// What the playground shows at byte `offset` of user file `file`: the interface of the item the
/// identifier there names (`interface_at`) or the effect's declaration (`effect_at`), else the
/// type of the innermost expression there (`type_in`). An item the elaboration left out
/// (surface.md §11) is answered from the whole-std analysis of the same text, whose files
/// `loader` reads (`Analysis::whole_std`): every answer is the whole-std load's.
pub fn hover(an: &Analysis, loader: &dyn Loader, file: FileId, offset: u32) -> Option<String> {
    let decl = match decl_at(an, file, offset) {
        Ok(decl) => decl,
        Err(_) => {
            let whole = an.whole_std(loader);
            let file = whole.file_named(an.sources().name(file))?;
            on_whole(decl_at(whole, file, offset))
        }
    };
    decl.or_else(|| type_in(an, file, offset))
}

/// The item's interface (`interface_at`), else the effect's declaration (`effect_at`), that the
/// identifier at byte `offset` of user file `file` names.
pub fn decl_at(an: &Analysis, file: FileId, offset: u32) -> Result<Option<String>, LeftOut<'_>> {
    match interface_at(an, file, offset)? {
        Some(decl) => Ok(Some(decl)),
        None => effect_at(an, file, offset),
    }
}

/// A lookup's answer on an analysis of the whole-std load, which leaves no item out.
pub fn on_whole<T>(found: Result<T, LeftOut<'_>>) -> T {
    found.unwrap_or_else(|l| panic!("internal error: the whole-std load left `{}` out", l.name()))
}

/// The doc comment (surface.md §15) of the item, method, op or field named by the identifier at
/// byte `offset` of user file `file`, when its declaration is in a surface file (std's too).
pub fn doc_at(an: &Analysis, file: FileId, offset: u32) -> Option<String> {
    let nav = an.nav();
    let target = nav.through_alias(nav.target_at(file, offset)?);
    if matches!(
        target,
        NavTarget::Local(_) | NavTarget::TypeParam(_) | NavTarget::Label(_)
    ) {
        return None;
    }
    let decl = nav.decl(target)?;
    let sm = an.sources();
    if !sm.name(decl.file).ends_with(".weir") {
        return None;
    }
    crate::doc::doc_at(sm.text(decl.file)?, decl.lo)
}
