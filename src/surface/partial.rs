//! What surface inference had settled in a program whose lowering failed (surface.md §8
//! "Partial types"): the type of each expression of the program's own files, by its span.

use std::cmp::Reverse;

use super::lower::{Failed, Lowered};
use super::value_rank;
use crate::syntax::{Child, ExprId, FileId, ItemId, Span, Ty};

/// One expression of a file: its file-absolute bytes, its id and its type.
#[derive(Clone, Debug)]
struct Typed {
    lo: u32,
    hi: u32,
    id: ExprId,
    ty: Ty,
}

/// The types of a rejected program's expressions in its own files (every file not the embedded
/// std's), each as its body's lowering left it (`lower::Failed`): a failed body's, `Error`
/// where inference settled none; a clean body's placeholder `Error` (a handler's `self`) is left
/// out. Per file, sorted by span, outermost first, one per span: of the expressions elaboration
/// makes at one span, the one `value_rank` puts last, the value of the surface expression
/// written there where lowering marked one (`Values`), as a program that elaborated answers.
/// Empty for a program that elaborated, whose lowering did not run, or loaded with
/// `Partial::Dropped`.
#[derive(Clone, Debug, Default)]
pub struct PartialTypes {
    files: Vec<(FileId, Vec<Typed>)>,
}

impl PartialTypes {
    /// The table of `failed`'s program over the files `own` holds of, but the items
    /// `relocated` holds of: a copy's expressions are its original's, all at the site
    /// instantiating it, never the code written there.
    pub(super) fn of(
        failed: &Failed,
        own: impl Fn(FileId) -> bool,
        relocated: impl Fn(ItemId) -> bool,
    ) -> PartialTypes {
        let Failed {
            lowered:
                Lowered {
                    program: p,
                    types,
                    origins,
                    ..
                },
            failed_bodies,
            ..
        } = failed;
        let anchor = |item: ItemId| match item {
            ItemId::FILE => Some(0),
            item => {
                (origins.binary_search_by_key(&item, |&(i, _)| i).ok()).map(|i| origins[i].1.lo)
            }
        };
        let bodies = (p.fns.iter())
            .filter(|f| own(f.span.file))
            .map(|f| &f.body)
            .chain(
                (p.handlers.iter().filter(|h| own(h.span.file)))
                    .flat_map(|h| h.clauses.iter().map(|c| &c.body).chain(&h.finally)),
            )
            .chain(
                (p.structs.iter().filter(|s| own(s.span.file)))
                    .filter_map(|s| s.drop.as_ref().map(|d| &d.body)),
            )
            .chain((p.consts.iter().filter(|c| own(c.span.file))).map(|c| &c.body));
        let mut files: Vec<(FileId, Vec<Typed>)> = Vec::new();
        let mut stack = Vec::new();
        for body in bodies {
            stack.push(Child::Block(body));
            while let Some(node) = stack.pop() {
                node.children(|c| stack.push(c));
                let Child::Expr(e) = node else { continue };
                let s = e.span;
                if !own(s.file) || relocated(s.item) {
                    continue;
                }
                let (Some(base), Some(ty)) = (anchor(s.item), types.get(e.id)) else {
                    continue;
                };
                if *ty == Ty::Error && !failed_bodies.contains(&e.id.item) {
                    continue;
                }
                let at = match files.iter().position(|(f, _)| *f == s.file) {
                    Some(at) => at,
                    None => {
                        files.push((s.file, Vec::new()));
                        files.len() - 1
                    }
                };
                files[at].1.push(Typed {
                    lo: base + s.lo,
                    hi: base + s.hi,
                    id: e.id,
                    ty: ty.clone(),
                });
            }
        }
        for (_, typed) in &mut files {
            typed.sort_unstable_by_key(|t| {
                let rank = value_rank(types.is_value(t.id), t.id, &t.ty);
                (t.lo, Reverse(t.hi), Reverse(rank))
            });
            typed.dedup_by_key(|t| (t.lo, t.hi));
        }
        PartialTypes { files }
    }

    /// Whether no expression is typed.
    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }

    fn file(&self, file: FileId) -> &[Typed] {
        (self.files.iter().find(|(f, _)| *f == file)).map_or(&[], |(_, typed)| typed)
    }

    /// The widest expression of `file` that starts at byte `lo` and ends by `hi`, with its type.
    pub fn of_span(&self, file: FileId, lo: u32, hi: u32) -> Option<(Span, &Ty)> {
        let typed = self.file(file);
        let from = typed.partition_point(|t| t.lo < lo);
        (typed[from..].iter())
            .take_while(|t| t.lo == lo)
            .find(|t| t.hi <= hi)
            .map(|t| t.at(file))
    }

    /// The innermost expression of `file` holding byte `offset` among those starting at or after
    /// byte `from`, the start of `offset`'s line, as the check's explain probe records a line's;
    /// with its type.
    pub fn at(&self, file: FileId, from: u32, offset: u32) -> Option<(Span, &Ty)> {
        let typed = self.file(file);
        let from = typed.partition_point(|t| t.lo < from);
        let upto = typed.partition_point(|t| t.lo <= offset);
        (typed[from..upto].iter().rev())
            .find(|t| offset < t.hi)
            .map(|t| t.at(file))
    }
}

impl Typed {
    fn at(&self, file: FileId) -> (Span, &Ty) {
        let span = Span {
            file,
            item: ItemId::FILE,
            lo: self.lo,
            hi: self.hi,
        };
        (span, &self.ty)
    }
}
