//! Errors of every phase (surface.md §1 "Errors of every phase"): the items an `S-` error
//! poisons, and the program without them, which the check still judges. The first enclosing
//! item wins, so a struct must take its lifted field defaults with it when removed.

use std::collections::HashSet;

use super::lower::LeftOut;
use super::read::ast::{self, ItemKind};
use super::{Removed, SRule, SurfaceError};
use crate::syntax::{FileId, Span};

/// What an error at a span poisons: a function's body, elaborated absent with its signature
/// kept, or a whole declaration, removed.
#[derive(Clone, Copy, Debug)]
enum Hit<'a> {
    /// The body block of a function, an inherent method or a provided trait method.
    Body(Span),
    /// A top-level item.
    Item(&'a ast::Item),
    /// An inherent method, by its name's span.
    Method(Span),
}

/// The poisoned items of one program, keyed by spans of its surface tree.
#[derive(Default)]
pub(super) struct Poison {
    /// What lowering leaves out: the absent bodies, the removed impls, the other removed items'
    /// names.
    left_out: LeftOut,
    /// The removed items: a top-level item by its span, an inherent method by its name's.
    removed: HashSet<Span>,
    /// The poisoned counts (absent bodies, removed items) at the last `apply`.
    applied: Option<(usize, usize)>,
}

/// Whether `at` starts in `s`.
fn within(at: Span, s: Span) -> bool {
    at.file == s.file && s.lo <= at.lo && at.lo < s.hi
}

/// What an error at `at` poisons in `files`, its declaration whatever its place when
/// `declaration`: `None` when it lies in no item (a `use` line, a file's start, the prelude).
fn hit(files: &[ast::File], at: Span, declaration: bool) -> Option<Hit<'_>> {
    let file = files.iter().find(|f| f.file == at.file)?;
    let item = file.items.iter().find(|i| within(at, i.span))?;
    let body =
        |f: &ast::Fn| (!declaration && within(at, f.body.span)).then_some(Hit::Body(f.body.span));
    Some(match &item.kind {
        ItemKind::Fn(f) => body(f).unwrap_or(Hit::Item(item)),
        ItemKind::Impl(i) if i.trait_.is_none() => {
            // A method runs from its name to its body's `}`: an error before the name (`pub`,
            // `fn`) or between methods lies in the `impl` itself.
            let method = (i.methods.iter().map(|(_, m)| m)).find(|m| {
                let s = Span {
                    lo: m.name.span.lo,
                    ..m.body.span
                };
                within(at, s)
            });
            match method {
                Some(m) => body(m).unwrap_or(Hit::Method(m.name.span)),
                None => Hit::Item(item),
            }
        }
        ItemKind::Trait(t) => (t.provided.iter())
            .find_map(body)
            .unwrap_or(Hit::Item(item)),
        _ => Hit::Item(item),
    })
}

/// The name an item declares, which a type may name: `None` for an `impl`.
fn declared(item: &ast::Item) -> Option<&str> {
    let name = match &item.kind {
        ItemKind::Effect(e) => &e.name,
        ItemKind::Limit(b) => &b.name,
        ItemKind::Row(r) => &r.name,
        ItemKind::Struct(s) => &s.name,
        ItemKind::Enum(e) => &e.name,
        ItemKind::Fn(f) => &f.name,
        ItemKind::Extern(x) => &x.name,
        ItemKind::Handler(h) => &h.name,
        ItemKind::Trait(t) => &t.name,
        ItemKind::Const(c) => &c.name,
        ItemKind::Impl(_) => return None,
        ItemKind::Builtin(b) => match b.form {
            ast::BuiltinForm::Fn { .. } => &b.name,
            ast::BuiltinForm::Type | ast::BuiltinForm::Effect | ast::BuiltinForm::Handler => {
                return None;
            }
        },
    };
    Some(&name.name)
}
impl Poison {
    /// Poisons what each error of `errors` lies in. False when one lies in no item, or none
    /// poisons anything not poisoned yet: the program has no part left to check then.
    pub(super) fn add<'e>(
        &mut self,
        files: &[ast::File],
        errors: impl IntoIterator<Item = &'e SurfaceError>,
    ) -> bool {
        let at: Vec<(Span, bool)> = (errors.into_iter())
            .filter(|e| e.rule != SRule::Inline)
            .map(|e| (e.span, e.rule == SRule::Cap))
            .collect();
        // An `S-Inline` error poisons nothing: the next round lowers each item without the hint
        // its file refused, so a program whose only errors are hints' is judged whole.
        if at.is_empty() {
            return self.applied.is_none();
        }
        self.add_at(files, at)
    }

    /// `add` for errors at each span, each with whether it poisons the declaration wherever it
    /// lies: an `S-Cap` says the row of the item lacks a capability, so its fix is in the
    /// declaration its callers read.
    pub(super) fn add_at(
        &mut self,
        files: &[ast::File],
        at: impl IntoIterator<Item = (Span, bool)>,
    ) -> bool {
        let mut grew = false;
        for (at, declaration) in at {
            let hit = hit(files, at, declaration);
            grew |= match hit {
                Some(Hit::Body(s)) => self.left_out.absent.insert(s),
                Some(Hit::Method(s)) => self.removed.insert(s),
                Some(Hit::Item(item)) => {
                    if let Some(name) = declared(item) {
                        self.left_out.removed.insert(name.to_string());
                    }
                    // A struct's field defaults are `const`s lifted into its file, each inside
                    // the struct's text, so an error in one hits the struct: both go.
                    if let ItemKind::Struct(s) = &item.kind {
                        self.remove_defaults(files, at, s);
                    }
                    let new = self.removed.insert(item.span);
                    if let ItemKind::Impl(i) = &item.kind
                        && new
                        && i.trait_.is_some()
                    {
                        self.left_out.impls.push((at.file, i.clone()));
                    }
                    new
                }
                None => return false,
            };
        }
        grew
    }

    /// Removes the `const`s struct `s`'s field defaults are lifted to (surface.md §3), in the
    /// file of `at`.
    fn remove_defaults(&mut self, files: &[ast::File], at: Span, s: &ast::Struct) {
        let Some(file) = files.iter().find(|f| f.file == at.file) else {
            return;
        };
        for d in s.fields.iter().filter_map(|f| f.default.as_ref()) {
            let lifted = file.items.iter().find(|i| {
                matches!(&i.kind, ItemKind::Const(c) if c.lifted.is_some() && c.name.name == d.name)
            });
            if let Some(i) = lifted {
                self.left_out.removed.insert(d.name.clone());
                self.removed.insert(i.span);
            }
        }
    }

    /// The next lowering round's input: `files` without the removed items, and what that
    /// lowering leaves out. A round follows only an `add` that poisoned something new, so each
    /// finds more poisoned than the last and the rounds end within the items' count: a round
    /// that finds no more would lower the same program again without end, and stops here instead.
    pub(super) fn apply(&mut self, files: &[ast::File]) -> (Vec<ast::File>, &LeftOut) {
        let size = (self.left_out.absent.len(), self.removed.len());
        assert!(
            self.applied != Some(size),
            "poison: a lowering round poisoned nothing new"
        );
        self.applied = Some(size);
        let kept = |i: &&ast::Item| !self.removed.contains(&i.span);
        let item = |i: &ast::Item| {
            let mut i = i.clone();
            if let ItemKind::Impl(imp) = &mut i.kind {
                imp.methods
                    .retain(|(_, m)| !self.removed.contains(&m.name.span));
            }
            i
        };
        let kept_files = (files.iter())
            .map(|f| ast::File {
                file: f.file,
                uses: f.uses.clone(),
                items: f.items.iter().filter(kept).map(item).collect(),
                bodies: f.bodies,
                // Reported by the first round, whose poison removed the item holding each.
                refused: Vec::new(),
            })
            .collect();
        (kept_files, &self.left_out)
    }

    /// Whether the entry's `main` is removed: the program is then checked as a library is, as
    /// the error its absence would be is the poison's, not the program's.
    pub(super) fn removed_main(&self, files: &[ast::File]) -> bool {
        let entry = files.iter().filter(|f| f.file == FileId::ENTRY);
        (entry.flat_map(|f| &f.items)).any(|i| {
            matches!(&i.kind, ItemKind::Fn(f) if f.name.name == "main")
                && self.removed.contains(&i.span)
        })
    }

    /// Every declaration removed, in program order: a `#[test]` function by its path, its
    /// file's `module` path and its name, any other item or inherent method by its span.
    pub(super) fn removals<'f>(
        &self,
        files: &[ast::File],
        module: impl Fn(FileId) -> &'f [String],
    ) -> Vec<Removed> {
        let mut out = Vec::new();
        for f in files {
            for i in &f.items {
                match &i.kind {
                    ItemKind::Fn(t) if i.test.is_some() && self.removed.contains(&i.span) => {
                        let mut path = module(f.file).to_vec();
                        path.push(t.name.name.clone());
                        out.push(Removed::Test {
                            path: path.join("::"),
                            at: i.span,
                        });
                    }
                    _ if self.removed.contains(&i.span) => {
                        out.push(Removed::Declaration { at: i.span })
                    }
                    ItemKind::Impl(imp) => out.extend(
                        (imp.methods.iter())
                            .filter(|(_, m)| self.removed.contains(&m.name.span))
                            .map(|(_, m)| Removed::Declaration { at: m.name.span }),
                    ),
                    _ => {}
                }
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::Poison;

    /// A round that poisoned nothing new (an `add` that answered true without growing, decision
    /// 9140's mutants) stops at once instead of lowering the same program again without end.
    #[test]
    fn a_round_that_poisons_nothing_new_stops() {
        let mut poison = Poison::default();
        poison.apply(&[]);
        let again = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| poison.apply(&[]).0));
        let payload = again.expect_err("a second round with nothing new poisoned stops");
        let msg = (payload.downcast_ref::<&str>().copied())
            .or_else(|| payload.downcast_ref::<String>().map(String::as_str));
        assert_eq!(msg, Some("poison: a lowering round poisoned nothing new"));
    }
}
