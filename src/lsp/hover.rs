//! `textDocument/hover`: a typed hole's facts, what the identifier at the position names or the
//! type of the expression there, then the doc comment of what it names.

use super::declared::decl::{self, Binder};
use super::declared::typing;
use super::text::{Lines, word_at};
use super::{DocEntry, doc_file};
use crate::check::{Rule, Watch};
use crate::json::Json;
use crate::surface::nav::{Target, TryExit};
use crate::surface::read::parse;
use crate::syntax::{self, FileId, Span};
use crate::{Analysis, query};

/// Hover: a typed hole's facts (its `W-Hole` diagnostic); else what the identifier at the
/// position names: a local as `name: Type`, a surface function, method or op by its signature
/// as `weir fmt` writes it and a field by its declaration (`decl::shown_decl`; std's too), any
/// other item by its interface and an effect by its declaration; else the type of the innermost
/// expression there, and on a `?` that converts its error the variant it wraps by (surface.md
/// §5). Then the doc comment of the item, method, op or field the identifier names
/// (surface.md §15). A type reads as the document's language writes it
/// (`query::editor_type`) and item names as the program's author writes them, as
/// diagnostics do. The report and each explain probe's check answer to `watch`; `None` once it
/// cancels.
pub(super) fn hover_on(
    an: &Analysis,
    doc: &DocEntry,
    line0: u32,
    col0: u32,
    watch: Watch<'_>,
) -> Option<Json> {
    let file = doc_file(an, &doc.path);
    let Some(offset) = Lines::new(&doc.text).lsp_offset(line0, col0) else {
        return Some(Json::Null);
    };
    let _ = an.report_watched(watch)?;
    let mut sections: Vec<String> = Vec::new();
    if let Some(hole) = hole_at(an, file, offset) {
        sections.push(format!("```text\n{hole}\n```"));
    } else {
        let (sm, nav) = (an.sources(), an.nav());
        let named = match nav.target_at(file, offset) {
            Some(Target::Local(binder)) => local_hover(an, file, offset, *binder, watch)?,
            // A use elaboration recorded where no such name is written (a tuple element is a
            // field of `std::tuple`'s struct) shows the expression's type instead.
            Some(t @ (Target::Item(_) | Target::Op(..) | Target::Field(..))) => (nav.decl(t))
                .filter(|d| sm.name(d.file).ends_with(".weir"))
                .filter(|d| {
                    sm.slice(*d)
                        .is_some_and(|name| name == word_at(&doc.text, offset))
                })
                .and_then(|d| decl::shown_decl(sm.text(d.file)?, d.lo)),
            // An item's alias shows the item.
            Some(t @ Target::Alias(_)) => (nav.aliased(t))
                .and_then(|t| nav.decl(t))
                .filter(|d| sm.name(d.file).ends_with(".weir"))
                .and_then(|d| decl::shown_decl(sm.text(d.file)?, d.lo)),
            // `self` is no binder of the navigation index: its method's receiver types it.
            None if an.elaboration().is_some() && word_at(&doc.text, offset) == "self" => {
                let (root, _) = parse::parse(FileId::ENTRY, &doc.text);
                decl::self_type(&root, &doc.text, offset).map(|ty| format!("self: {ty}"))
            }
            _ => None,
        };
        // The language server loads the whole of std (`cache.rs`): no item is left out.
        let shown = named.or_else(|| query::on_whole(query::decl_at(an, file, offset)));
        let shown = match shown {
            Some(shown) => Some(shown),
            None => type_at(an, file, offset, None, watch)?,
        };
        if let Some(shown) = shown {
            sections.push(format!("```weir\n{}\n```", shown.trim_end()));
        }
        if let Some((variant, exit)) = nav.conversion_at(file, offset) {
            sections.push(match exit {
                TryExit::Throws => format!("`?` converts: an `Err(e)` throws `{variant}(e)`"),
                TryExit::Returns => {
                    format!("`?` converts: an `Err(e)` returns `Err({variant}(e))`")
                }
            });
        }
    }
    if let Some(doc) = query::doc_at(an, file, offset) {
        sections.push(doc);
    }
    if sections.is_empty() {
        return Some(Json::Null);
    }
    let contents = Json::obj([
        ("kind", Json::Str("markdown".into())),
        ("value", Json::Str(sections.join("\n\n"))),
    ]);
    Some(Json::obj([("contents", contents)]))
}

/// The type an editor shows of an expression of `file` (`query::editor_type`): the widest one
/// starting at byte `lo` and ending by `hi`, or without `hi` the innermost one holding `lo`. The
/// outer `None` once `watch` cancels the probe's check.
fn type_at(
    an: &Analysis,
    file: FileId,
    lo: u32,
    hi: Option<u32>,
    watch: Watch<'_>,
) -> Option<Option<String>> {
    query::editor_type(an, file, lo, hi, Some(watch))
}

/// Show a local by its binding before trying the first use: dereferencing it or
/// indexing a loop source can give a different type at the use site.
fn local_hover(
    an: &Analysis,
    file: FileId,
    offset: u32,
    binder: Span,
    watch: Watch<'_>,
) -> Option<Option<String>> {
    let Some(text) = an.sources().text(binder.file) else {
        return Some(None);
    };
    let Some(name) = text.get(binder.lo as usize..binder.hi as usize) else {
        return Some(None);
    };
    let name = syntax::plain_name(name);
    let show = |ty: String| format!("{name}: {ty}");
    let mut declared = None;
    if an.elaboration().is_some() {
        let (root, _) = parse::parse(FileId::ENTRY, text);
        let ty = match decl::binder_at(&root, binder.lo) {
            Binder::Typed(lo, hi) => {
                Some(decl::one_line(&text[lo as usize..hi as usize]).into_owned())
            }
            Binder::Init(lo, hi) => {
                let checked = type_at(an, binder.file, lo, Some(hi), watch)?;
                if checked.is_none() {
                    declared = typing::init_type(Some((an, binder.file)), root, text, lo, hi);
                }
                checked
            }
            Binder::Unknown => {
                if let Some(head) = decl::installation(&root, text, binder.lo) {
                    return Some(Some(head));
                }
                None
            }
            Binder::Recv(..) => None,
        };
        if ty.is_some() {
            return Some(ty.map(show));
        }
    }
    let target = Target::Local(binder);
    let written = |s: Span| {
        let text = an.sources().text(s.file)?;
        text.get(s.lo as usize..s.hi as usize)
    };
    // A read the sugar made of the binder sits at the sugar's span (a chunk loop's, at the loop's).
    let read = (an.nav().uses(&target)).find(|u| written(*u) == written(binder));
    if let Some(first) = read
        && let Some(ty) = type_at(an, first.file, first.lo, None, watch)?
    {
        return Some(Some(show(ty)));
    }
    Some(
        type_at(an, file, offset, None, watch)?
            .or(declared)
            .map(show),
    )
}

/// The `W-Hole` diagnostic of the hole at byte `offset` of `file`, as the diagnostic list carries
/// it: its message, then each note.
fn hole_at(an: &Analysis, file: FileId, offset: u32) -> Option<String> {
    let sm = an.sources();
    let at = syntax::loc_at(sm.text(file)?, offset);
    let d = (an.report().ok()?.diags.iter()).find(|d| {
        let (f, lo, hi) = sm.range(d.span);
        d.rule == Rule::Hole && f == file && lo <= at && at < hi
    })?;
    let mut out = d.message(sm);
    for n in &d.notes {
        out.push_str("\n- ");
        out.push_str(&n.message(sm));
    }
    Some(out)
}
