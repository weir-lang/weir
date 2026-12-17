//! `textDocument/signatureHelp` for `.weir` documents: inside a call's argument list, the
//! callee's declaration (its `with` row and `requires` included) with the parameter the position
//! is at. The call is found on the buffer's lossless tree by its brackets (`call_at`), so a
//! buffer in mid-edit still has one. The callee is what the navigation index of the document's
//! analysis resolves it to, so a method is its receiver type's. While the buffer does not
//! elaborate, it is resolved in the analysis of the last text that did: at the place the edit
//! maps it to, else by its name there (`by_name`), a method's among those of its receiver's type.

use std::collections::HashMap;
use std::sync::Arc;
use std::sync::atomic::Ordering;

use super::cache::{Settled, Shared, elaborated};
use super::declared::decl::{self, Binder};
use super::reads;
use super::text::{Edit, Lines};
use super::{DocEntry, doc_file};
use crate::check::Watch;
use crate::json::Json;
use crate::surface::nav::Target;
use crate::surface::read::cst::{Node, SyntaxKind as K};
use crate::surface::read::lex::{Sym, Token, TokenKind};
use crate::syntax::{FileId, Span};
use crate::{Analysis, query};

/// How a call is written, which says whether a method's receiver is among its arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Form {
    /// `f(a)`, `T::m(r, a)`: every parameter is in the list.
    Call,
    /// `r.m(a)`: the receiver is written before `.`; its bytes when it is one name.
    Method(Option<(u32, u32)>),
}

/// The call whose argument list holds a position: its callee's name, how it is written, and the
/// argument the position is in, counted by the commas of the call's own list before it.
#[derive(Debug, PartialEq, Eq)]
struct CallAt {
    callee: (u32, u32),
    form: Form,
    arg: u32,
}

/// A bracket the scan is inside: its kind, the rank of its token, and the commas of its own
/// list so far.
struct Open {
    sym: Sym,
    rank: usize,
    commas: u32,
}

/// The call around byte `offset` of `src`, whose tree is `root`: the innermost `(` not yet
/// closed whose list holds the position directly or through a tuple, array or other bracket that
/// is not a call (a block, `{`, ends the search), and which follows a name (`f(`, `e.m(`,
/// `f::<T>(`) that does not declare a function. A comma counts in the bracket it is written in,
/// never inside a string, a closure's parameters or a type's arguments.
fn call_at(root: &Node, src: &str, offset: u32) -> Option<CallAt> {
    let mut toks: Vec<&Token> = Vec::new();
    let mut stack: Vec<Open> = Vec::new();
    root.each_token_in(&mut |holder, t| {
        if t.lo >= offset || t.is_trivia() {
            return;
        }
        if let TokenKind::Sym(s) = t.kind {
            match s {
                Sym::LParen | Sym::LBracket | Sym::LBrace => stack.push(Open {
                    sym: s,
                    rank: toks.len(),
                    commas: 0,
                }),
                Sym::RParen | Sym::RBracket | Sym::RBrace => {
                    let open = match s {
                        Sym::RParen => Sym::LParen,
                        Sym::RBracket => Sym::LBracket,
                        _ => Sym::LBrace,
                    };
                    if let Some(at) = stack.iter().rposition(|o| o.sym == open) {
                        stack.truncate(at);
                    }
                }
                Sym::Comma if !matches!(holder.kind, K::ExprClosure | K::TArgs | K::TParams) => {
                    if let Some(top) = stack.last_mut() {
                        top.commas += 1;
                    }
                }
                _ => {}
            }
        }
        toks.push(t);
    });
    for open in stack.iter().rev() {
        match open.sym {
            Sym::LBrace => return None,
            Sym::LBracket => continue,
            _ => {}
        }
        if let Some((callee, form)) = callee_before(&toks, open.rank, src) {
            return Some(CallAt {
                callee: (callee.lo, callee.hi),
                form,
                arg: open.commas,
            });
        }
    }
    None
}

/// The name a `(` at rank `paren` of `toks` calls, and how the call is written: the identifier
/// before it, or before a turbofish (`f::<T>(`); `None` for a grouping or tuple `(`, a keyword's
/// (`if (`) and a declaration's parameters (`fn f(`).
fn callee_before<'t>(toks: &[&'t Token], paren: usize, src: &str) -> Option<(&'t Token, Form)> {
    let mut at = paren.checked_sub(1)?;
    if toks[at].kind == TokenKind::Sym(Sym::Gt) {
        let mut depth = 0u32;
        loop {
            match toks[at].kind {
                TokenKind::Sym(Sym::Gt) => depth += 1,
                TokenKind::Sym(Sym::Lt) => depth -= 1,
                _ => {}
            }
            if depth == 0 {
                break;
            }
            at = at.checked_sub(1)?;
        }
        at = at.checked_sub(1)?;
        (toks[at].kind == TokenKind::Sym(Sym::ColonColon)).then_some(())?;
        at = at.checked_sub(1)?;
    }
    let name = toks[at];
    (name.kind == TokenKind::Ident).then_some(())?;
    let before = |n: usize| at.checked_sub(n).map(|b| toks[b]);
    match before(1) {
        Some(t) if t.kind == TokenKind::Kw && t.text(src) == "fn" => None,
        Some(t) if t.kind == TokenKind::Sym(Sym::Dot) => {
            let recv = before(2).filter(|r| r.kind == TokenKind::Ident);
            Some((name, Form::Method(recv.map(|r| (r.lo, r.hi)))))
        }
        _ => Some((name, Form::Call)),
    }
}

/// A callee's declaration as signature help shows it: on one line, the bytes of each parameter
/// in it, its doc comment, and whether its first parameter is a method's receiver.
#[derive(Debug, PartialEq, Eq)]
struct Signature {
    label: String,
    params: Vec<(u32, u32)>,
    doc: Option<String>,
    recv: bool,
}

impl Signature {
    /// The parameter argument `call.arg` of `call` is, the receiver counted for a call written
    /// as a method's; the last one for an argument past them.
    fn active(&self, call: &CallAt) -> u32 {
        let recv = self.recv && matches!(call.form, Form::Method(_));
        let at = call.arg + u32::from(recv);
        at.min(self.params.len().saturating_sub(1) as u32)
    }
}

/// The signature of declaration `n` of `src`: a function's, method's, extern's or op's with
/// its parameters, a variant's with its fields; `None` for any other node.
fn signature_of(n: &Node, src: &str) -> Option<Signature> {
    let param: fn(K) -> bool = match n.kind {
        K::Fn | K::ImplMethod | K::TraitMethod | K::Extern => |k| matches!(k, K::Param | K::Recv),
        K::Op => |k| k == K::OpParam,
        K::Variant => |k| k == K::Ty,
        _ => return None,
    };
    let label = decl::signature(n, src).into_owned();
    let mut from = label.find('(').unwrap_or(label.len());
    let mut params = Vec::new();
    for p in n.child_nodes().filter(|c| param(c.kind)) {
        let written = p.text(src);
        let text = decl::one_line(&written);
        let Some(at) = label[from..].find(text.trim()).map(|at| from + at) else {
            break;
        };
        from = at + text.trim().len();
        params.push((utf16_len(&label[..at]), utf16_len(&label[..from])));
    }
    Some(Signature {
        recv: n.child_node(K::Recv).is_some(),
        doc: n.doc(src),
        params,
        label,
    })
}

fn utf16_len(s: &str) -> u32 {
    s.encode_utf16().count() as u32
}

/// The declaration node in `root` whose name is the identifier at byte `at`.
fn declared_at(root: &Node, at: u32) -> Option<&Node> {
    let n = root.documented_at(at)?;
    let named = n.tokens().find(|t| t.kind == TokenKind::Ident);
    named.filter(|t| t.lo == at).map(|_| n)
}

/// The signature of the declaration whose name is at `d`, in `an`'s sources.
fn signature_at(an: &Analysis, d: Span) -> Option<Signature> {
    let src = an.sources().text(d.file)?;
    let root = reads::tree(src);
    signature_of(declared_at(&root, d.lo)?, src)
}

/// The signature of what the name at bytes `callee` of `file` names in `an`, as the navigation
/// index resolved it; `None` when it resolved it to no function, method, op or variant.
fn resolved(an: &Analysis, file: FileId, callee: (u32, u32)) -> Option<Signature> {
    signature_at(an, query::definition(an, file, callee.0)?)
}

/// The starts of the identifier `name` in `text`.
fn idents<'t>(text: &'t str, name: &'t str) -> impl Iterator<Item = u32> + 't {
    let word = |b: Option<&u8>| b.is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_');
    (text.match_indices(name))
        .filter(move |(i, _)| {
            let bytes = text.as_bytes();
            !word(i.checked_sub(1).and_then(|p| bytes.get(p))) && !word(bytes.get(i + name.len()))
        })
        .map(|(i, _)| i as u32)
}

/// The name of the type whose methods a value of type `ty` has: behind its borrows, origins and
/// box (`P` of `&mut {p} Box<P>`).
fn type_head(ty: &str) -> &str {
    let mut t = ty.trim_start();
    loop {
        let next = (t.strip_prefix('&'))
            .or_else(|| t.strip_prefix("mut "))
            .or_else(|| {
                t.strip_prefix('{')
                    .and_then(|r| Some(&r[r.find('}')? + 1..]))
            })
            .or_else(|| t.strip_prefix("Box<"));
        match next {
            Some(rest) => t = rest.trim_start(),
            None => break,
        }
    }
    let end = (t.find(|c: char| !(c.is_alphanumeric() || c == '_'))).unwrap_or(t.len());
    &t[..end]
}

/// The type `an`'s check gives the local whose binder is at `binder` of `file`, whose text and
/// tree are `text` and `root`: as its declaration writes it, else as its `let`'s initializer's.
/// The outer `None` once `watch` cancels the check.
fn local_type(
    an: &Arc<Analysis>,
    file: FileId,
    (text, root): (&str, &Node),
    binder: u32,
    watch: Watch<'_>,
) -> Option<Option<String>> {
    Some(match decl::binder_at(root, binder) {
        Binder::Typed(lo, hi) => Some(decl::one_line(&text[lo as usize..hi as usize]).into_owned()),
        Binder::Recv(lo, _) => decl::self_type(root, text, lo),
        Binder::Init(lo, hi) => match reads::types(an, file, watch)? {
            Some(ex) => query::spanning_type(an, &ex, file, lo, hi),
            None => query::editor_type(an, file, lo, Some(hi), Some(watch))?,
        },
        Binder::Unknown => None,
    })
}

/// The type an `impl` holding the declaration at `d` of `root` (the tree of `src`) is for.
fn impl_head(root: &Node, src: &str, d: u32) -> Option<String> {
    let mut n = root;
    loop {
        if n.kind == K::Impl {
            return decl::impl_type(n, src).map(|t| type_head(t).to_string());
        }
        n = n.child_nodes().find(|c| (c.lo..c.hi).contains(&d))?;
    }
}

/// The callee of `call`, written in `new` where the last text that elaborated, `old`'s user file
/// `file`, has nothing (it was typed since): the declarations its name resolves to anywhere in
/// that text, the one declaration a plain call's name has, or among a method call's those of the
/// type its receiver, a local in that text, has. The outer `None` once `watch` cancels.
fn by_name(
    old: &Arc<Analysis>,
    file: FileId,
    new: &str,
    call: &CallAt,
    watch: Watch<'_>,
) -> Option<Option<Signature>> {
    let Some(text) = old.sources().text(file) else {
        return Some(None);
    };
    let name = &new[call.callee.0 as usize..call.callee.1 as usize];
    let mut decls: Vec<Span> = Vec::new();
    for d in idents(text, name).filter_map(|at| query::definition(old, file, at)) {
        if !decls.contains(&d) {
            decls.push(d);
        }
    }
    let Form::Method(recv) = call.form else {
        return Some(signatures(old, &decls, &|_, _, _, _| true).next());
    };
    let method = |n: &Node| matches!(n.kind, K::ImplMethod | K::TraitMethod);
    let any_method = |n: &Node, _: &Node, _: &str, _: u32| method(n);
    let mut methods = signatures(old, &decls, &any_method);
    let (first, second) = (methods.next(), methods.next());
    if second.is_none() {
        return Some(first);
    }
    let Some(recv) = recv.map(|(a, b)| &new[a as usize..b as usize]) else {
        return Some(None);
    };
    let nav = old.nav();
    let binder = (idents(text, recv))
        .filter_map(|at| match nav.target_at(file, at)? {
            Target::Local(b) => Some(b.lo),
            _ => None,
        })
        .last();
    let Some(binder) = binder else {
        return Some(None);
    };
    let root = reads::tree(text);
    let Some(ty) = local_type(old, file, (text, &root), binder, watch)? else {
        return Some(None);
    };
    let head = type_head(&ty);
    let of_type = |n: &Node, root: &Node, src: &str, at: u32| {
        method(n) && impl_head(root, src, at).as_deref() == Some(head)
    };
    Some(signatures(old, &decls, &of_type).next())
}

/// What a declaration is to `signatures`: its node, its file's tree and text, and the byte its
/// name starts at.
type Keep<'k> = dyn Fn(&Node, &Node, &str, u32) -> bool + 'k;

/// The signatures of the declarations at `decls`, in `an`'s sources, that `keep` keeps.
fn signatures<'a>(
    an: &'a Analysis,
    decls: &'a [Span],
    keep: &'a Keep<'a>,
) -> impl Iterator<Item = Signature> + 'a {
    decls.iter().filter_map(move |&d| {
        let src = an.sources().text(d.file)?;
        let root = reads::tree(src);
        let n = declared_at(&root, d.lo)?;
        keep(n, &root, src, d.lo).then(|| signature_of(n, src))?
    })
}

/// `textDocument/signatureHelp` at a position of `doc`, `uri`'s text, whose analysis is `an`:
/// the callee resolved in `an`, else, when its program did not elaborate, in the analysis of the
/// last text of `uri` that did (`elaborated`), where the callee is unchanged since or by its
/// name; `null` outside a call or when nothing resolves it, and in a `.w` document. `None` once
/// `watch` cancels.
pub(super) fn signature_on(
    an: &Arc<Analysis>,
    doc: &DocEntry,
    docs: &HashMap<String, DocEntry>,
    uri: &str,
    shared: &Shared,
    (line0, col0): (u32, u32),
    watch: Watch<'_>,
) -> Option<Json> {
    let offset = Lines::new(&doc.text).lsp_offset(line0, col0);
    let Some(offset) = offset.filter(|_| doc.path.ends_with(".weir")) else {
        return Some(Json::Null);
    };
    let Some(call) = call_at(&reads::tree(&doc.text), &doc.text, offset) else {
        return Some(Json::Null);
    };
    let mut sig = resolved(an, doc_file(an, &doc.path), call.callee);
    if sig.is_none()
        && an.program().is_err()
        && let Some(old) = elaborated(shared, uri, Settled::Program, doc, docs, watch)
    {
        let file = doc_file(&old, &doc.path);
        let text = old.sources().text(file).unwrap_or_default();
        let edit = Edit::between(text, &doc.text);
        let callee = Span {
            lo: call.callee.0,
            hi: call.callee.1,
            ..Span::default()
        };
        sig = match edit.map_span(callee, false) {
            Some(was) => resolved(&old, file, (was.lo, was.hi)),
            None => by_name(&old, file, &doc.text, &call, watch)?,
        };
    }
    if watch.cancel.load(Ordering::Relaxed) {
        return None;
    }
    let Some(sig) = sig else {
        return Some(Json::Null);
    };
    let active = sig.active(&call);
    let params = (sig.params.iter())
        .map(|&(lo, hi)| {
            let label = Json::Arr(vec![Json::Int(lo.into()), Json::Int(hi.into())]);
            Json::obj([("label", label)])
        })
        .collect();
    let mut fields = vec![
        ("label", Json::Str(sig.label)),
        ("parameters", Json::Arr(params)),
        ("activeParameter", Json::Int(active.into())),
    ];
    if let Some(doc) = sig.doc {
        let value = Json::obj([
            ("kind", Json::Str("markdown".into())),
            ("value", Json::Str(doc)),
        ]);
        fields.push(("documentation", value));
    }
    Some(Json::obj([
        ("signatures", Json::Arr(vec![Json::obj(fields)])),
        ("activeSignature", Json::Int(0)),
        ("activeParameter", Json::Int(active.into())),
    ]))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::surface::read::parse;

    fn call(src: &str, marker: &str) -> Option<(String, Option<String>, u32)> {
        let offset = src.find(marker).expect("marker") as u32;
        let src = src.replace(marker, "");
        let (root, _) = parse::parse(FileId::ENTRY, &src);
        let text = |(a, b): (u32, u32)| src[a as usize..b as usize].to_string();
        call_at(&root, &src, offset).map(|c| {
            let recv = match c.form {
                Form::Call => None,
                Form::Method(r) => Some(r.map_or_else(|| "?".into(), text)),
            };
            (text(c.callee), recv, c.arg)
        })
    }

    /// Commas inside nested calls, strings, closures' parameters, indexing and type arguments are
    /// not the call's own; a block ends the search, a declaration's list is no call.
    #[test]
    fn the_call_and_argument_come_from_the_brackets() {
        let at = |n: &str, arg| Some((n.to_string(), None, arg));
        assert_eq!(call("fn m() { f(1, g(2, 3), $) }", "$"), at("f", 2));
        assert_eq!(call("fn m() { f(1, g(2, $3)) }", "$"), at("g", 1));
        assert_eq!(call("fn m() { f(\"a, b\", $) }", "$"), at("f", 1));
        assert_eq!(
            call("fn m() { v.push(|a, b| a, $) }", "$"),
            Some(("push".into(), Some("v".into()), 1))
        );
        assert_eq!(
            call("fn m() { g().push($) }", "$"),
            Some(("push".into(), Some("?".into()), 0))
        );
        assert_eq!(call("fn m() { f::<Map<A, B>>(x, $) }", "$"), at("f", 1));
        assert_eq!(call("fn m() { f([1, 2], ($, 3)) }", "$"), at("f", 1));
        assert_eq!(call("fn m() { f(1, v[$]) }", "$"), at("f", 1));
        assert_eq!(call("fn m() -> Int { return f(1, $) }", "$"), at("f", 1));
        assert_eq!(call("fn m() { f(1, $", "$"), at("f", 1));
        assert_eq!(call("fn m() { f(|x| { g$ }) }", "$"), None);
        assert_eq!(call("fn m() { f(1) $}", "$"), None);
        assert_eq!(call("fn m(a: Int, $) {}", "$"), None);
        assert_eq!(call("fn m() { if (a$) {} }", "$"), None);
    }

    fn sig_at(src: &str, name: &str) -> Signature {
        let (root, _) = parse::parse(FileId::ENTRY, src);
        let at = src.find(name).expect("name") as u32;
        let n = root.documented_at(at).expect("declaration");
        signature_of(n, src).expect("signature")
    }

    fn shown(sig: &Signature) -> Vec<&str> {
        (sig.params.iter())
            .map(|&(lo, hi)| &sig.label[lo as usize..hi as usize])
            .collect()
    }

    /// Each parameter's bytes are found in the one-line label, the receiver among them; an op's
    /// and a variant's too.
    #[test]
    fn parameters_are_located_in_the_label() {
        let src = "impl P {\n    /// Moves.\n    fn go(&mut self, by: Int,\n          to: Buf<Int>) -> Int with Panic requires by > 0 { 1 }\n}\n";
        let sig = sig_at(src, "go");
        assert_eq!(
            sig.label,
            "fn go(&mut self, by: Int, to: Buf<Int>) -> Int with Panic requires by > 0"
        );
        assert_eq!(shown(&sig), ["&mut self", "by: Int", "to: Buf<Int>"]);
        assert!(sig.recv);
        assert_eq!(sig.doc.as_deref(), Some("Moves."));
        let op = sig_at("effect Log {\n    fn line(m: Str, n: Int);\n}\n", "line");
        assert_eq!(shown(&op), ["m: Str", "n: Int"]);
        let variant = sig_at("enum E {\n    Pair(Int, Str),\n}\n", "Pair");
        assert_eq!(shown(&variant), ["Int", "Str"]);
    }

    /// The receiver counts only for a call written as a method's; an argument past the last
    /// parameter is at the last.
    #[test]
    fn the_active_parameter_counts_the_receiver_and_stays_in_range() {
        let sig = |recv, n| Signature {
            label: String::new(),
            params: vec![(0, 0); n],
            doc: None,
            recv,
        };
        let call = |form, arg| CallAt {
            callee: (0, 0),
            form,
            arg,
        };
        assert_eq!(sig(true, 3).active(&call(Form::Method(None), 1)), 2);
        assert_eq!(sig(true, 3).active(&call(Form::Call, 1)), 1);
        assert_eq!(sig(false, 3).active(&call(Form::Method(None), 1)), 1);
        assert_eq!(sig(false, 2).active(&call(Form::Call, 4)), 1);
        assert_eq!(sig(false, 0).active(&call(Form::Call, 1)), 0);
    }

    /// The type whose methods a receiver has, behind borrows, origins and a box.
    #[test]
    fn a_type_head_is_behind_borrows_and_boxes() {
        assert_eq!(type_head("&mut {p} Box<P<Int>> in r"), "P");
        assert_eq!(type_head("Buf<u8>"), "Buf");
        assert_eq!(type_head("& Q"), "Q");
    }

    /// A name's occurrences are whole identifiers only.
    #[test]
    fn occurrences_are_whole_identifiers() {
        let text = "add adder _add add_ x.add( Add 1add add";
        let found: Vec<u32> = idents(text, "add").collect();
        assert_eq!(found, [0, 22, 36]);
    }
}
