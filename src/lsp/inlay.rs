//! `textDocument/inlayHint` for `.weir` documents: what elaboration knows that the text does not
//! say. The type of a `let` written without one, from the check (`let_sites`, typed by one
//! check of the range, `Analysis::explain_types_watched`), and the capability row of a closure
//! passed for an `Fn` bound, which surface code never writes: elaboration infers it from what
//! the body performs (surface.md §10 "A closure literal's row", `row_site`). A function's row is
//! always written (decision 351), so it has none.

use std::collections::HashMap;
use std::sync::Arc;
use std::sync::atomic::Ordering;

use super::cache::{Settled, Shared, elaborated};
use super::declared::decl::{self, Binder};
use super::reads;
use super::text::{Edit, Lines};
use super::{DocEntry, doc_file};
use crate::Analysis;
use crate::check::{self, Watch};
use crate::json::Json;
use crate::surface::lower;
use crate::surface::read::cst::{Child, Node, SyntaxKind as K};
use crate::syntax::{Block, CapParam, ExprId, FileId, Program, SourceMap, Span, SurfaceTy, rename};

/// A `let` binding one name written without a type: where the statement starts, where the name
/// ends, and the bytes of its initializer, whose type is the name's.
#[derive(Debug, PartialEq, Eq)]
struct LetSite {
    stmt: u32,
    at: u32,
    init: (u32, u32),
}

/// The `let`s of the tree `root` that start in bytes `lo..=hi` and bind one name written
/// without a type, in source order.
fn let_sites(root: &Node, (lo, hi): (u32, u32)) -> Vec<LetSite> {
    fn walk(n: &Node, (lo, hi): (u32, u32), out: &mut Vec<LetSite>) {
        for c in n.child_nodes().filter(|c| c.lo <= hi && lo <= c.hi) {
            if c.kind == K::StmtLet
                && lo <= c.lo
                && let Some((name, Binder::Init(a, b))) = decl::let_binder(c)
            {
                out.push(LetSite {
                    stmt: c.lo,
                    at: name.hi,
                    init: (a, b),
                });
            }
            walk(c, (lo, hi), out);
        }
    }
    let mut out = Vec::new();
    walk(root, (lo, hi), &mut out);
    out
}

/// The initializer of each `let` of `prog` written in `file` without a type, by the byte its
/// statement starts at. Keyed by the statement, not the initializer: a row instance's copy of a
/// function (`f__row_…`) has every expression and statement at the call it was made for, which
/// may be an initializer's start but never a `let`'s.
fn let_inits(prog: &Program, sm: &SourceMap, file: FileId) -> HashMap<u32, ExprId> {
    let mut out = HashMap::new();
    let mut walk = |b: &Block| {
        check::walk_nodes(b, &mut |n| {
            if let check::Node::Let(_, span, None, init) = n
                && span.file == file
            {
                out.entry(sm.offset(span)).or_insert(init.id);
            }
        })
    };
    for f in &prog.fns {
        walk(&f.body);
    }
    for h in &prog.handlers {
        h.clauses.iter().for_each(|c| walk(&c.body));
        h.finally.iter().for_each(&mut walk);
    }
    out
}

/// The closure literal of the tree `root` spanning exactly bytes `lo..hi`: one whose text the
/// edit since a hint's analysis left whole, not grown past it.
fn closure_at(root: &Node, (lo, hi): (u32, u32)) -> Option<&Node> {
    let mut n = root;
    while n.kind != K::ExprClosure || n.lo != lo {
        n = n.child_nodes().find(|c| (c.lo..c.hi).contains(&lo))?;
    }
    (n.hi == hi).then_some(n)
}

/// Where the row of closure literal `n` is written: after its parameters and result type,
/// before its body.
fn row_site(n: &Node) -> Option<u32> {
    let body = n.child_nodes().last()?;
    let before = (n.children.iter()).filter_map(|c| match c {
        Child::Node(c) if c.hi <= body.lo => Some(c.hi),
        Child::Token(t) if t.hi <= body.lo && !t.is_trivia() => Some(t.hi),
        _ => None,
    });
    before.max()
}

/// A row as an atom list, `with A, B<T>`, its names as the surface writes them at `at`;
/// `None` for an empty one.
fn row_label(sm: &SourceMap, at: Span, caps: &[CapParam]) -> Option<String> {
    let atoms: Vec<String> = (caps.iter())
        .map(|c| {
            let atom = match c.effect_args.as_slice() {
                [] => c.effect.clone(),
                args => {
                    let args: Vec<String> =
                        args.iter().map(|(t, _)| SurfaceTy(t).to_string()).collect();
                    format!("{}<{}>", c.effect, args.join(", "))
                }
            };
            rename(sm, at, &atom).into_owned()
        })
        .collect();
    (!atoms.is_empty()).then(|| format!("with {}", atoms.join(", ")))
}

/// What a hint shows, which says where it sits against the text before it.
#[derive(Clone, Copy)]
enum Shows {
    /// `: T`, right after a `let`'s name.
    Type,
    /// `with A, B`, a space after a closure's parameters.
    Row,
}

/// One hint: its byte in the document, what it shows, and its text.
struct Hint {
    at: u32,
    shows: Shows,
    label: String,
}

/// `textDocument/inlayHint` over the LSP range `start..end` of `doc`, `uri`'s text, whose
/// analysis is `an`: read off `an` when its program elaborated, else off the analysis of the last
/// text of `uri` whose program did (`elaborated`), each hint where the edit since leaves its
/// whole `let` or closure unchanged. `None` once `watch` cancels; none in a `.w` document.
pub(super) fn inlay_on(
    an: &Arc<Analysis>,
    doc: &DocEntry,
    docs: &HashMap<String, DocEntry>,
    uri: &str,
    shared: &Shared,
    (start, end): ((u32, u32), (u32, u32)),
    watch: Watch<'_>,
) -> Option<Json> {
    let lines = Lines::new(&doc.text);
    let range = lines
        .lsp_offset(start.0, start.1)
        .zip((lines.lsp_offset(end.0, end.1)).or(Some(doc.text.len() as u32)));
    let none = Some(Json::Arr(Vec::new()));
    let Some((lo, hi)) = range.filter(|_| doc.path.ends_with(".weir")) else {
        return none;
    };
    let an = match an.program() {
        Ok(_) => Some(Arc::clone(an)),
        Err(_) => elaborated(shared, uri, Settled::Program, doc, docs, watch),
    };
    // A load the cancel cut short answers the cancel, not an empty list.
    if watch.cancel.load(Ordering::Relaxed) {
        return None;
    }
    let Some(an) = an else {
        return none;
    };
    let (Ok(prog), file) = (an.program(), doc_file(&an, &doc.path)) else {
        return none;
    };
    let sm = an.sources();
    let edit = Edit::between(sm.text(file).unwrap_or_default(), &doc.text);
    let root = reads::tree(&doc.text);
    let mut hints = Vec::new();

    let inits = let_inits(prog, sm, file);
    let mut lets: HashMap<ExprId, u32> = (let_sites(&root, (lo, hi)).iter())
        .filter_map(|s| {
            let whole = Span {
                lo: s.stmt,
                hi: s.init.1,
                ..Span::default()
            };
            let was = edit.map_span(whole, false)?;
            Some((*inits.get(&was.lo)?, s.at))
        })
        .collect();
    if !lets.is_empty()
        && let Some(ex) = reads::types(&an, file, watch)?
    {
        for e in ex.expr_types() {
            let Some(at) = lets.remove(&e.id) else {
                continue;
            };
            let ty = rename(sm, e.span, &SurfaceTy(&e.ty).to_string()).into_owned();
            if !ty.contains("{error}") {
                hints.push(Hint {
                    at,
                    shows: Shows::Type,
                    label: format!(": {ty}"),
                });
            }
        }
    }

    // A literal in a row-generic item has an impl per row instance after its own: the first
    // names the row the literal is written with, its stand-ins included.
    let mut seen: Vec<u32> = Vec::new();
    for (span, caps) in lower::literal_rows(prog).filter(|(span, _)| span.file == file) {
        let at = sm.offset(span);
        if seen.contains(&at) {
            continue;
        }
        seen.push(at);
        let was = Span {
            lo: at,
            hi: at + (span.hi - span.lo),
            ..span
        };
        let Some(now) = edit
            .map_span(was, true)
            .filter(|s| (lo..=hi).contains(&s.lo))
        else {
            continue;
        };
        if let Some(site) = closure_at(&root, (now.lo, now.hi)).and_then(row_site)
            && let Some(label) = row_label(sm, span, caps)
        {
            hints.push(Hint {
                at: site,
                shows: Shows::Row,
                label,
            });
        }
    }

    hints.sort_by_key(|h| h.at);
    let json = |h: Hint| {
        Json::obj([
            ("position", lines.offset_pos(h.at)),
            ("label", Json::Str(h.label)),
            ("kind", Json::Int(1)),
            ("paddingLeft", Json::Bool(matches!(h.shows, Shows::Row))),
        ])
    };
    Some(Json::Arr(hints.into_iter().map(json).collect()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::surface::read::parse;

    /// Only a `let` binding one name without a type is a site, and only in the range.
    #[test]
    fn untyped_lets_in_the_range_are_sites() {
        let src = "fn m() {\n    let a = 1;\n    let b: Int = 2;\n    let (c, d) = (3, 4);\n    let e = f(a);\n}\n";
        let (root, _) = parse::parse(FileId::ENTRY, src);
        let shown = |range| -> Vec<(String, String)> {
            (let_sites(&root, range).iter())
                .map(|s| {
                    let name_lo = src[..s.at as usize].rfind(' ').expect("space") + 1;
                    let init = &src[s.init.0 as usize..s.init.1 as usize];
                    (src[name_lo..s.at as usize].to_string(), init.to_string())
                })
                .collect()
        };
        let all = (0, src.len() as u32);
        let want = |v: &[(&str, &str)]| -> Vec<(String, String)> {
            v.iter()
                .map(|(a, b)| (a.to_string(), b.to_string()))
                .collect()
        };
        assert_eq!(shown(all), want(&[("a", "1"), ("e", "f(a)")]));
        let tail = src.find("let e").expect("let e") as u32;
        assert_eq!(shown((tail, src.len() as u32)), want(&[("e", "f(a)")]));
    }

    /// A closure's row goes after its parameters and written result type, before its body; a
    /// closure is found only by its whole span.
    #[test]
    fn the_row_site_is_before_the_body() {
        let src = "fn m() { g(|x| x + 1); g(|x: Int| -> Int { x }); g(|| 1) }\n";
        let (root, _) = parse::parse(FileId::ENTRY, src);
        let span = |lit: &str| {
            let lo = src.find(lit).expect("closure") as u32;
            (lo, lo + lit.len() as u32)
        };
        let site = |lit: &str| {
            let at = closure_at(&root, span(lit))
                .and_then(row_site)
                .expect("site") as usize;
            src[..at].rsplit(['(', ' ']).next().map(str::to_owned)
        };
        assert_eq!(site("|x| x + 1").as_deref(), Some("|x|"));
        assert_eq!(site("|x: Int| -> Int { x }").as_deref(), Some("Int"));
        assert_eq!(site("|| 1").as_deref(), Some("||"));
        let (lo, hi) = span("|x| x + 1");
        assert!(closure_at(&root, (lo, hi - 1)).is_none());
        assert!(closure_at(&root, (1, hi)).is_none());
        let call = src.find("g(").expect("call") as u32;
        assert!(closure_at(&root, (call, hi)).is_none());
        for whole in ["g(|x| x + 1)", "g(|x| x + 1);"] {
            assert!(closure_at(&root, span(whole)).is_none(), "{whole}");
        }
    }
}
