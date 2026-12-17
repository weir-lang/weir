//! The edits a client applies: `textDocument/formatting` (`weir fmt`'s output) and
//! `textDocument/codeAction` (the fixes of the diagnostics on the requested lines).

use super::protocol::{make_lsp_diag, make_use_hint};
use super::text::Lines;
use super::{DocEntry, doc_file};
use crate::Analysis;
use crate::check::Watch;
use crate::diagnostics::{self, Code, FixClass, Location, Scope};
use crate::json::Json;
use crate::surface::SRule;
use crate::surface::read::format;

/// `textDocument/formatting`: `weir fmt`'s output as one whole-document edit. Only `.weir` files
/// have a formatter, and a document that does not parse gets no edit.
pub(super) fn formatting_on(path: &str, text: &str) -> Json {
    if !path.ends_with(".weir") {
        return Json::Arr(Vec::new());
    }
    let Ok(formatted) = format::format(text) else {
        return Json::Arr(Vec::new());
    };
    if formatted == text {
        return Json::Arr(Vec::new());
    }
    let range = Lines::new(text).offsets_range(0, text.len() as u32);
    Json::Arr(vec![Json::obj([
        ("range", range),
        ("newText", Json::Str(formatted)),
    ])])
}

/// `textDocument/codeAction`: each suggested or machine-applicable fix (the `fixes` of
/// `weir check --format json`) of a diagnostic on lines `start..=end` of this file whose edits
/// all lie in this file, an `S-Cap` on the lines of its notes too: they are its unit's other
/// uses of the capability, which its one fix answers (surface.md §12). A machine-applicable fix
/// is the preferred action. `None` when `watch` cancels the check.
pub(super) fn code_actions_on(
    an: &Analysis,
    doc: &DocEntry,
    uri: &str,
    start: u32,
    end: u32,
    watch: Watch<'_>,
) -> Option<Json> {
    let _ = an.report_watched(watch)?;
    let file = doc_file(an, &doc.path);
    let lines = Lines::new(&doc.text);
    let mut actions = Vec::new();
    let on = |l: &Location| {
        l.file_id == file
            && l.line.saturating_sub(1) <= end
            && l.end_line.saturating_sub(1) >= start
    };
    for d in diagnostics::collect(an, Scope::Check) {
        // On one of a folded `S-Cap`'s other uses, the action answers the hint shown there.
        let uses = d.code == Code::Surface(SRule::Cap);
        let lsp_diag = if d.primary.file_id != file {
            continue;
        } else if on(&d.primary) {
            let range = lines.loc_range(&d.primary);
            make_lsp_diag(
                range,
                d.severity,
                d.code.name(),
                &d.message,
                Vec::new(),
                d.tag,
            )
        } else if let Some(n) = (d.notes.iter()).find(|n| uses && on(&n.location)) {
            let range = lines.loc_range(&n.location);
            make_use_hint(range, &n.message, &d.primary, Vec::new())
        } else {
            continue;
        };
        for fix in &d.fixes {
            // A help with no edit (R-Canon's missing impl) is no action.
            if fix.edits.is_empty() || fix.edits.iter().any(|e| e.location.file_id != file) {
                continue;
            }
            let edits = (fix.edits.iter())
                .map(|e| {
                    Json::obj([
                        ("range", lines.loc_range(&e.location)),
                        ("newText", Json::Str(e.new_text.clone())),
                    ])
                })
                .collect();
            let changes = Json::Obj(vec![(uri.to_string(), Json::Arr(edits))]);
            actions.push(Json::obj([
                ("title", Json::Str(fix.title.clone())),
                ("kind", Json::Str("quickfix".into())),
                ("diagnostics", Json::Arr(vec![lsp_diag.clone()])),
                (
                    "isPreferred",
                    Json::Bool(fix.class == FixClass::MachineApplicable),
                ),
                ("edit", Json::obj([("changes", changes)])),
            ]));
        }
    }
    Some(Json::Arr(actions))
}
