//! What lowering reported (surface.md §1 "Errors of every phase"): the errors, the warnings and
//! the prelude clashes, with what is recorded beside an error (the ambiguous variant uses, the
//! unresolved names, the error nodes), so a trial lowering undoes its reports with the rest.

use std::collections::HashSet;

use crate::surface::read::ast;
use crate::surface::{SRule, SurfaceError};
use crate::syntax::{FileId, Span};

#[derive(Clone, Default)]
pub struct Report {
    errors: Vec<SurfaceError>,
    /// The warnings of the bodies lowered (design decision 91), never errors: a program whose
    /// only reports are warnings lowers as it would without them. A body lowered twice (an arm
    /// in two leaves) reports again, which `finish` folds.
    warnings: Vec<SurfaceError>,
    /// A root-module item named as a prelude item, per declaration: it replaces the prelude's
    /// for every file lowered after, so these are the only errors reported (`finish`).
    prelude_clashes: Vec<SurfaceError>,
    /// The names no scope of their file resolves that were reported there (`unresolved`), in
    /// report order: each is reported once per file, its later uses following from the first.
    unresolved: Vec<(FileId, String)>,
    /// The uses an ambiguous unqualified variant name was reported at (step 4 or 5), in report
    /// order.
    ambiguous: Vec<Span>,
    /// Where each `error_node` a body lowering made stands, which a reported error must account
    /// for (`account_error_nodes`).
    error_nodes: Vec<Span>,
    /// Each field step whose base has no such field, with its report: the check makes it
    /// (W-Name, W-Type) of a program that lowers, and it leads what follows from it in one that
    /// does not.
    no_fields: Vec<SurfaceError>,
    /// Each perform of an op its effect has not, and each name of a capability where a value is
    /// due, of the body being lowered: the check tells them (W-Name) of a body that it comes to,
    /// `body` of one that failed.
    below: Vec<SurfaceError>,
    /// Whether the declarations reported an error (`declared`): a struct may then lack a field
    /// its text has, which nothing here says.
    bad_decls: bool,
}

/// How far each list of a `Report` reached: what a trial lowering rolls back to.
#[derive(Clone, Copy)]
pub struct Mark {
    errors: usize,
    unresolved: usize,
    ambiguous: usize,
    error_nodes: usize,
    no_fields: usize,
    below: usize,
}

/// The reports `keep_since` lifted off, which `restore` puts back after a rollback.
pub struct Kept {
    errors: Vec<SurfaceError>,
    unresolved: Vec<(FileId, String)>,
    ambiguous: Vec<Span>,
}

/// What lowering reported once it ends: the program's errors (the prelude clashes alone when
/// there is one), and its warnings, each once, in report order.
pub struct Reported {
    pub errors: Result<(), Vec<SurfaceError>>,
    pub warnings: Vec<SurfaceError>,
}

impl Report {
    pub fn err(&mut self, rule: SRule, span: Span, msg: impl Into<String>) {
        self.errors.push(SurfaceError::new(rule, span, msg));
    }

    pub fn push(&mut self, e: SurfaceError) {
        self.errors.push(e);
    }

    /// A root-module item named as a prelude item (`finish`).
    pub fn prelude_clash(&mut self, e: SurfaceError) {
        self.prelude_clashes.push(e);
    }

    /// A lowered body's errors and warnings, after those reported so far.
    pub fn body(&mut self, errors: Vec<SurfaceError>, warnings: Vec<SurfaceError>) {
        self.errors.extend(errors);
        self.warnings.extend(warnings);
    }

    /// Whether an error was reported.
    pub fn has_errors(&self) -> bool {
        !self.errors.is_empty()
    }

    pub fn mark(&self) -> Mark {
        Mark {
            errors: self.errors.len(),
            unresolved: self.unresolved.len(),
            ambiguous: self.ambiguous.len(),
            error_nodes: self.error_nodes.len(),
            no_fields: self.no_fields.len(),
            below: self.below.len(),
        }
    }

    /// Whether no error was reported since `m`.
    pub fn clean_since(&self, m: Mark) -> bool {
        self.errors.len() == m.errors
    }

    /// Appends `note` to the message of each error reported since `m` that `which` picks.
    pub fn note_since(&mut self, m: Mark, note: &str, which: impl Fn(&SurfaceError) -> bool) {
        for e in &mut self.errors[m.errors..] {
            if which(e) {
                e.msg.push_str(note);
            }
        }
    }

    /// Undoes every report since `m`.
    pub fn rollback(&mut self, m: Mark) {
        self.errors.truncate(m.errors);
        self.error_nodes.truncate(m.error_nodes);
        self.no_fields.truncate(m.no_fields);
        self.below.truncate(m.below);
        self.ambiguous.truncate(m.ambiguous);
        self.unresolved.truncate(m.unresolved);
    }

    /// Undoes each error reported since `m` that repeats one reported before it: a type lowered
    /// a second time, a field's default's, reports only what the first lowering did not.
    pub fn drop_repeats_since(&mut self, m: Mark) {
        let (before, since) = self.errors.split_at(m.errors);
        let kept: Vec<SurfaceError> = (since.iter())
            .filter(|e| !before.contains(e))
            .cloned()
            .collect();
        self.errors.truncate(m.errors);
        self.errors.extend(kept);
    }

    /// Undoes the errors reported since `m`, and only them: a lowering repeated (an arm in two
    /// leaves) reports what it records once.
    pub fn drop_errors_since(&mut self, m: Mark) {
        self.errors.truncate(m.errors);
    }

    /// Lifts off the errors reported since `m`, with the ambiguous uses and unresolved names
    /// reported with them, so a `rollback` to `m` keeps them once they are `restore`d.
    pub fn keep_since(&mut self, m: Mark) -> Kept {
        Kept {
            errors: self.errors.split_off(m.errors),
            ambiguous: self.ambiguous.split_off(m.ambiguous),
            unresolved: self.unresolved.split_off(m.unresolved),
        }
    }

    pub fn restore(&mut self, kept: Kept) {
        self.errors.extend(kept.errors);
        self.ambiguous.extend(kept.ambiguous);
        self.unresolved.extend(kept.unresolved);
    }

    /// Whether an ambiguous variant name was reported at `span`.
    pub fn ambiguous_at(&self, span: Span) -> bool {
        self.ambiguous.contains(&span)
    }

    /// `S-Name` at `id`, an unqualified variant name the enums `enums` (as the file writes them,
    /// two or more: each caller resolves a single one) all have, once per use.
    pub fn ambiguous_variant(&mut self, id: &ast::Ident, enums: &[String]) {
        if self.ambiguous.contains(&id.span) {
            return;
        }
        self.ambiguous.push(id.span);
        let v = &id.name;
        let list = |sep: &str, f: &dyn Fn(&String) -> String| {
            let items: Vec<String> = enums.iter().map(f).collect();
            let (last, rest) = (items.split_last()).expect("an ambiguity names two enums or more");
            format!("{}{sep}{last}", rest.join(", "))
        };
        let of = list(" and of ", &|e| format!("`{e}`"));
        let write = list(" or ", &|e| format!("`{e}::{v}`"));
        let msg = format!("`{v}` names a variant of {of}: write {write}");
        self.err(SRule::Name, id.span, msg);
    }

    /// `S-Name` for `id`, a name no scope of its file binds in any namespace, with `msg` the
    /// report: once per name and file, later uses following from the first (as rustc reports an
    /// unresolved import), and, when std declares a `pub` item of that name, with the `use` that
    /// imports it (`; it is `std::buf::Buf`: add `use std::buf::{Buf};``). Reached only through
    /// `Env::unresolved`, which holds the rule for when the hint applies.
    pub(super) fn unresolved(&mut self, id: &ast::Ident, msg: String) {
        let hint = match crate::stdlib::module_of(&id.name) {
            Some(m) => {
                let n = &id.name;
                format!("; it is `std::{m}::{n}`: add `use std::{m}::{{{n}}};`")
            }
            None => String::new(),
        };
        self.wrong_kind(id, format!("{msg}{hint}"));
    }

    /// `S-Name` for `id`, a name in scope that is another kind of item than its use needs, with
    /// `msg` the report: once per name and file, as `unresolved` reports, and with no `use`
    /// hint, since std's item of that name is not the one written.
    pub fn wrong_kind(&mut self, id: &ast::Ident, msg: String) {
        let key = (id.span.file, id.name.clone());
        if self.unresolved.contains(&key) {
            return;
        }
        self.unresolved.push(key);
        self.err(SRule::Name, id.span, msg);
    }

    /// An error node a body lowering made at `span`, which a reported error must account for.
    pub fn error_node(&mut self, span: Span) {
        self.error_nodes.push(span);
    }

    /// Every declaration is lowered, and the bodies follow.
    pub fn declared(&mut self) {
        self.bad_decls = self.has_errors();
    }

    /// What is at `span` is no op or no value, as `msg` says (`below`).
    pub fn below(&mut self, span: Span, msg: String) {
        (self.below).push(SurfaceError::new(SRule::Name, span, msg));
    }

    /// `errors`, a body's that began at `m`, with what the check would have told of it where that
    /// does not come to it: one that `failed`, or has a node that stands for an error.
    pub fn with_below(&mut self, m: Mark, failed: bool, errors: &mut Vec<SurfaceError>) {
        let below = self.below.split_off(m.below);
        if !failed && self.error_nodes.len() == m.error_nodes {
            return;
        }
        for e in below {
            let at = (errors.iter())
                .position(|x| x.span.lo >= e.span.lo)
                .unwrap_or(errors.len());
            errors.insert(at, e);
        }
    }

    /// The field step at `span` names a field its base has not, as `msg` says.
    pub fn no_field(&mut self, span: Span, msg: String) {
        (self.no_fields).push(SurfaceError::new(SRule::Name, span, msg));
    }

    /// `lower_program`'s check once every body is lowered. A program that does not lower is
    /// never checked, so the fields it names that are not there (`no_field`) are reported now,
    /// first, unless a declaration was at fault. Each `error_node` stands where an error was reported, so one with no error
    /// standing (a lowering that undid its report but kept what it implied) is reported here,
    /// never elaborated as `()` in a program that checks.
    pub fn account_error_nodes(&mut self) {
        if !self.bad_decls && (self.has_errors() || !self.error_nodes.is_empty()) {
            let mut lead: Vec<SurfaceError> = Vec::new();
            for e in std::mem::take(&mut self.no_fields) {
                if !lead.iter().chain(&self.errors).any(|x| x.span == e.span) {
                    lead.push(e);
                }
            }
            self.errors.splice(..0, lead);
        }
        if self.errors.is_empty()
            && let Some(&span) = self.error_nodes.first()
        {
            let msg = format!(
                "internal error: this expression was lowered as an error, but no error was reported; {}",
                crate::BUG_NOTE
            );
            self.err(SRule::Name, span, msg);
        }
    }

    /// What was reported, taken: the prelude clashes when there is one, else the errors, each
    /// unit's uses of a capability it lacks one error (`fold_lacks`).
    pub fn finish(&mut self) -> Reported {
        let clashes = std::mem::take(&mut self.prelude_clashes);
        let errors = if !clashes.is_empty() {
            Err(clashes)
        } else if self.errors.is_empty() {
            Ok(())
        } else {
            // A shared operand of two comparisons is one written use of an unknown name.
            self.errors.dedup_by(|a, b| a.rule == SRule::Name && a == b);
            Err(crate::surface::fold_lacks(std::mem::take(&mut self.errors)))
        };
        let mut seen = HashSet::new();
        let mut warnings = std::mem::take(&mut self.warnings);
        warnings.retain(|w| seen.insert((w.rule, w.span, w.msg.clone())));
        Reported { errors, warnings }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::ItemId;

    fn sp(lo: u32) -> Span {
        Span {
            file: FileId::ENTRY,
            item: ItemId::FILE,
            lo,
            hi: lo + 1,
        }
    }

    /// An arm lowered in a second leaf drops the errors it reports again, and only them: the
    /// ambiguous use it recorded the first time stays recorded.
    #[test]
    fn drop_errors_since_keeps_the_other_lists() {
        let mut report = Report::default();
        assert!(!report.has_errors());
        let m = report.mark();
        report.err(SRule::Name, sp(1), "first");
        assert!(report.has_errors());
        report.ambiguous.push(sp(2));
        report.drop_errors_since(m);
        assert!(report.clean_since(m) && !report.has_errors());
        assert!(report.ambiguous_at(sp(2)));
    }
}
