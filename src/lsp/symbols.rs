//! `textDocument/documentSymbol`: the items of a `.weir` document, each impl's or trait's
//! methods nested under it, from the document's own parse.

use super::text::Lines;
use crate::json::Json;
use crate::surface::read::{ast, parse};
use crate::syntax::{FileId, Span};

/// The LSP `SymbolKind` of each kind of item.
#[derive(Clone, Copy)]
enum SymbolKind {
    Class = 5,
    Method = 6,
    Enum = 10,
    Interface = 11,
    Function = 12,
    Constant = 14,
    Object = 19,
    Struct = 23,
    TypeParameter = 26,
}

/// The user items of a `.weir` document with their declaration ranges, and each impl's or trait's
/// methods nested under it. A `.w` document has no surface items, so it has none.
pub(super) fn document_symbols(path: &str, text: &str) -> Json {
    if !path.ends_with(".weir") {
        return Json::Arr(Vec::new());
    }
    let (node, _) = parse::parse(FileId::ENTRY, text);
    let Ok(ast) = parse::build(FileId::ENTRY, text, &node) else {
        return Json::Arr(Vec::new());
    };
    let lines = Lines::new(text);
    // The `const`s expressions written in place elaborate to are no symbols the file declares.
    let written =
        |item: &&ast::Item| !matches!(&item.kind, ast::ItemKind::Const(c) if c.lifted.is_some());
    Json::Arr(
        ast.items
            .iter()
            .filter(written)
            .map(|item| item_symbol(item, &lines))
            .collect(),
    )
}

fn item_symbol(item: &ast::Item, lines: &Lines<'_>) -> Json {
    let sym = |name: &ast::Ident, kind: SymbolKind, children: Vec<Json>| {
        symbol(lines, &name.name, kind, item.span, name.span, children)
    };
    match &item.kind {
        ast::ItemKind::Fn(f) => {
            let mut s = sym(&f.name, SymbolKind::Function, Vec::new());
            // A `#[test]` (systems.md §13.1): an entry of `weir test`.
            if let (Some(_), Json::Obj(fields)) = (item.test, &mut s) {
                fields.push(("detail".into(), Json::Str("test".into())));
            }
            s
        }
        ast::ItemKind::Extern(x) if x.storage.is_some() => {
            sym(&x.name, SymbolKind::Constant, Vec::new())
        }
        ast::ItemKind::Extern(x) => sym(&x.name, SymbolKind::Function, Vec::new()),
        ast::ItemKind::Struct(s) => sym(&s.name, SymbolKind::Struct, Vec::new()),
        ast::ItemKind::Enum(e) => sym(&e.name, SymbolKind::Enum, Vec::new()),
        ast::ItemKind::Effect(e) => sym(&e.name, SymbolKind::Interface, Vec::new()),
        ast::ItemKind::Handler(h) => sym(&h.name, SymbolKind::Class, Vec::new()),
        ast::ItemKind::Limit(b) => sym(&b.name, SymbolKind::TypeParameter, Vec::new()),
        ast::ItemKind::Row(r) => sym(&r.name, SymbolKind::Interface, Vec::new()),
        ast::ItemKind::Const(c) => sym(&c.name, SymbolKind::Constant, Vec::new()),
        ast::ItemKind::Builtin(b) => match b.form {
            ast::BuiltinForm::Fn { .. } => sym(&b.name, SymbolKind::Function, Vec::new()),
            ast::BuiltinForm::Type => sym(&b.name, SymbolKind::Struct, Vec::new()),
            ast::BuiltinForm::Effect => sym(&b.name, SymbolKind::Interface, Vec::new()),
            ast::BuiltinForm::Handler => sym(&b.name, SymbolKind::Class, Vec::new()),
        },
        ast::ItemKind::Trait(t) => {
            let member = |name: &ast::Ident, kind, range: Span| {
                (
                    range.lo,
                    symbol(lines, &name.name, kind, range, name.span, Vec::new()),
                )
            };
            let mut members: Vec<(u32, Json)> = (t.types.iter())
                .map(|x| member(x, SymbolKind::TypeParameter, x.span))
                .chain(
                    t.consts
                        .iter()
                        .map(|c| member(&c.name, SymbolKind::Constant, c.span)),
                )
                .chain(
                    t.methods
                        .iter()
                        .map(|m| member(&m.name, SymbolKind::Method, m.span)),
                )
                .chain(t.provided.iter().map(|f| {
                    let range = Span {
                        hi: f.body.span.hi,
                        ..f.name.span
                    };
                    member(&f.name, SymbolKind::Method, range)
                }))
                .collect();
            members.sort_by_key(|(lo, _)| *lo);
            let methods = members.into_iter().map(|(_, s)| s).collect();
            sym(&t.name, SymbolKind::Interface, methods)
        }
        ast::ItemKind::Impl(i) => {
            // The header as written (`impl Trait for Ty`), through its type; `pub impl` does not parse.
            let head = lines.slice(item.span.lo, i.ty.span.hi);
            let methods = (i.methods.iter())
                .map(|(_, f)| {
                    let range = Span {
                        hi: f.body.span.hi,
                        ..f.name.span
                    };
                    symbol(
                        lines,
                        &f.name.name,
                        SymbolKind::Method,
                        range,
                        f.name.span,
                        Vec::new(),
                    )
                })
                .collect();
            symbol(
                lines,
                head,
                SymbolKind::Object,
                item.span,
                item.span,
                methods,
            )
        }
    }
}

/// A `DocumentSymbol`: `name` over `range`, selected at `sel`, with `children`.
fn symbol(
    lines: &Lines<'_>,
    name: &str,
    kind: SymbolKind,
    range: Span,
    sel: Span,
    children: Vec<Json>,
) -> Json {
    let at = |s: Span| lines.offsets_range(s.lo, s.hi);
    Json::obj([
        ("name", Json::Str(name.into())),
        ("kind", Json::Int(kind as i64)),
        ("range", at(range)),
        ("selectionRange", at(sel)),
        ("children", Json::Arr(children)),
    ])
}
