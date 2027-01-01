//! What a program loads of std by the names it writes (surface.md §11, decision 8700): a
//! prelude-type module only when a non-std file names one of its type's methods or consts, and
//! a std `use` line of `LAZY_STD_USES` only when a file that can reach its module's items names
//! one that reaches the line, or when the program can call a trait impl the line gates. Both
//! are read off identifiers alone, never off a failed lookup: an item the program does not
//! name is one no code of it can call.

use crate::fxhash::FxSet;

use super::read::ast;
use super::read::cst::{Node, SyntaxKind as K};
use super::read::lex::{Sym, Token, TokenKind};

/// The `use` lines of std a program follows only when it names an item of their file that
/// reaches the line's names, calls a trait impl the line gates, or loads the line's module
/// another way: by the file's module and the module the line loads, both within std, the line
/// writing the second as its path. `std::char`'s methods over `std::unicode` (decision 8441),
/// whose tables a program that calls none of them never parses; `std::string`'s and
/// `std::str`'s Unicode case mappings over the same tables; `Str`'s methods that answer a
/// `String`, so a program calling only `"…".chars()` never parses `std::string`; and the
/// `Debug`, `Display`, `Encode`, `Decode` and `Arbitrary` impls of std's types in their own
/// modules, with what only they reach, so a program that shows, encodes, decodes and draws
/// none of them loads none of `std::debug`, `std::string`, `std::codec` and `std::prop` for
/// them; and the text helpers of
/// `std::time` and `std::fs` over `std::bytes` and `std::scan`, `write_fmt` in
/// `std::fs`, `std::fs`'s `Metadata` times over `std::calendar`, `arg_string` in `std::env`,
/// the assertions in `std::test`, and `Result`'s `unwrap`, `expect`, `unwrap_err` and
/// `expect_err`, which show what they drop by its `Debug` text.
pub(crate) const LAZY_STD_USES: &[(&str, &str)] = &[
    ("args", "debug"),
    ("args", "string"),
    ("base64", "debug"),
    ("base64", "string"),
    ("btree", "debug"),
    ("btree", "prop"),
    ("btree", "string"),
    ("calendar", "debug"),
    ("calendar", "string"),
    ("char", "unicode"),
    ("codec", "debug"),
    ("deque", "debug"),
    ("deque", "prop"),
    ("deque", "string"),
    ("effect", "debug"),
    ("env", "string"),
    ("error", "debug"),
    ("error", "string"),
    ("fs", "bytes"),
    ("fs", "calendar"),
    ("fs", "debug"),
    ("fs", "scan"),
    ("fs", "string"),
    ("glob", "debug"),
    ("glob", "string"),
    ("heap", "debug"),
    ("heap", "string"),
    ("hex", "debug"),
    ("hex", "string"),
    ("ip", "debug"),
    ("ip", "string"),
    ("log", "debug"),
    ("map", "codec"),
    ("map", "debug"),
    ("map", "prop"),
    ("map", "string"),
    ("net", "debug"),
    ("path", "debug"),
    ("path", "string"),
    ("percent", "debug"),
    ("percent", "string"),
    ("rand", "debug"),
    ("rand", "string"),
    ("regex", "debug"),
    ("result", "debug"),
    ("result", "string"),
    ("set", "debug"),
    ("set", "prop"),
    ("set", "string"),
    ("sim", "debug"),
    ("str", "string"),
    ("str", "unicode"),
    ("string", "unicode"),
    ("sync", "debug"),
    ("test", "debug"),
    ("test", "string"),
    ("time", "bytes"),
    ("time", "debug"),
    ("time", "string"),
    ("toml", "debug"),
    ("ucd", "debug"),
    ("wire", "debug"),
    ("wire", "string"),
];

/// The traits whose impls a lazy line gates: an impl of one in the line's file, for any type,
/// is kept exactly when the line is followed. Each by its module and name, with its methods,
/// which a call names without naming the trait (surface.md §10), so a program writing one
/// follows the line. Every other use of the trait (a bound, a derive, `debugged`, `to_bytes`,
/// an `f"…"` hole) names an item of its module or loads it, and a loaded module follows the
/// line.
pub(crate) const GATED_TRAITS: &[GatedTrait] = &[
    GatedTrait::new("codec", "Decode", &["decode"]),
    GatedTrait::new("codec", "Encode", &["encode"]),
    GatedTrait::new("debug", "Debug", &["debug"]),
    GatedTrait::new("prop", "Arbitrary", &["arbitrary"]),
    GatedTrait::new("string", "Display", &["fmt"]),
];

/// A trait whose impls a lazy line gates, by the trait's identity: its module and its name as
/// that module declares it.
#[derive(Debug, PartialEq)]
pub(crate) struct GatedTrait {
    /// Its module within std, which is the lazy line's path.
    pub module: &'static str,
    pub name: &'static str,
    /// Its methods, required and provided.
    pub methods: &'static [&'static str],
}

impl GatedTrait {
    const fn new(
        module: &'static str,
        name: &'static str,
        methods: &'static [&'static str],
    ) -> Self {
        GatedTrait {
            module,
            name,
            methods,
        }
    }
}

/// The gated trait that the trait path `prefix::name` of an impl names in a std file whose
/// `use` lines are `uses`: a bare name by the list importing it (under any alias), a path by
/// its sibling module (`debug::Debug`). std writes no other form of a gated trait's path
/// (`tests::gated_trait_names_are_their_traits_alone`).
fn gated_trait<'a>(
    uses: &[ast::Use],
    mut prefix: impl Iterator<Item = &'a str>,
    name: &str,
) -> Option<&'static GatedTrait> {
    let (module, declared) = match (prefix.next(), prefix.next()) {
        (None, _) => uses.iter().find_map(|u| {
            let ([m], ast::UseNames::List(ns)) = (&u.path[..], &u.names) else {
                return None;
            };
            let n = ns.iter().find(|n| n.bound().name == name)?;
            Some((m.name.as_str(), n.name.name.as_str()))
        })?,
        (Some(m), None) => (m, name),
        _ => return None,
    };
    GATED_TRAITS
        .iter()
        .find(|g| g.module == module && g.name == declared)
}

/// The module within std that `LAZY_STD_USES` says the `use` path `key` of the file of module
/// `module` loads, when it is one of its lines.
pub(crate) fn lazy_use(module: &[String], key: &[String]) -> Option<&'static str> {
    let [std, file] = module else { return None };
    let [path] = key else { return None };
    if std != crate::stdlib::NAME {
        return None;
    }
    let (_, target) = (LAZY_STD_USES.iter()).find(|(m, k)| m == file && k == path)?;
    Some(target)
}

/// Each entry `ty__name` of the committed `.iface` text `iface` of a std module, in text order:
/// its `ty`, its name, and whether only its type's path names it: a const, or a function with no
/// receiver (`ExitCode::from`). Of a module holding a prelude type's methods
/// and consts, these are theirs where `ty` is the type (every one of them is `pub`, which
/// tests/std.rs checks); the module's other entries' `ty` names no prelude type.
pub(crate) fn prelude_names(iface: &str) -> impl Iterator<Item = (&str, &str, bool)> {
    (iface.lines())
        .filter_map(|l| {
            let l = l.strip_prefix("pub ")?;
            let (konst, l) = l.strip_prefix("const ").map_or((false, l), |r| (true, r));
            let l = l.strip_prefix("unsafe ").unwrap_or(l);
            (l.strip_prefix("fn ").map(|r| (r, false))).or(konst.then_some((l, true)))
        })
        .filter_map(|(rest, konst)| {
            let (ty, rest) = rest.split_once("__")?;
            let name = rest
                .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                .next()?;
            Some((ty, name, konst || !rest.contains("(__self:")))
        })
}

/// What the files outside std write, read in one pass over their tokens (a comment or a
/// literal names nothing): the names a lazy line, a prelude type's method or a std item the
/// declaration passes take is reached by.
#[derive(Default)]
pub(crate) struct Written {
    /// Every identifier.
    pub idents: FxSet<Box<str>>,
    /// Each prelude type's const, as `(type, name)`, written as the path `type::name`: a const
    /// is named only by its type's path, so `u64::MAX` and a type parameter `E` load no module
    /// of `f64`'s (decision 10490).
    pub consts: FxSet<(&'static str, &'static str)>,
    /// The keys of the tokens the lowerer turns into calls of std (`trigger`).
    pub triggers: FxSet<&'static str>,
    /// Every identifier written after a `.`, a method's or a field's name: what reaches
    /// `std::bytes`, whose functions are methods of a byte view.
    pub methods: FxSet<Box<str>>,
}

/// Adds to `out` what the tree `root` of text `src` writes, its const paths among `consts`.
pub(crate) fn written(
    root: &Node,
    src: &str,
    consts: &[(&'static str, &'static str)],
    out: &mut Written,
) {
    // The two tokens before `t`, trivia skipped.
    let mut before: [Option<&Token>; 2] = [None, None];
    root.each_token_in(&mut |node, t| {
        if t.is_trivia() {
            return;
        }
        if let Some(k) = trigger(node, t, src) {
            out.triggers.insert(k);
        }
        if t.kind == TokenKind::Ident {
            let text = t.text(src);
            if !out.idents.contains(text) {
                out.idents.insert(text.into());
            }
            if let [_, Some(dot)] = before
                && dot.kind == TokenKind::Sym(Sym::Dot)
                && !out.methods.contains(text)
            {
                out.methods.insert(text.into());
            }
            if let [Some(ty), Some(sep)] = before
                && ty.kind == TokenKind::Ident
                && sep.kind == TokenKind::Sym(Sym::ColonColon)
                && let Some(&p) =
                    (consts.iter()).find(|(pt, pn)| *pt == ty.text(src) && *pn == text)
            {
                out.consts.insert(p);
            }
        }
        before = [before[1], Some(t)];
    });
}

/// The key of a token of text `src` that makes the lowerer call std (the lowering's `SUGAR`), by
/// the node holding it: a comparison but one Core W makes itself (`builtin_comparison`), a
/// string literal pattern (tested by `==`), a `const` a pattern may name as one, an index or an
/// array, a range, a `for`, a closure-trait bound, a tuple's parenthesis (in an expression, a
/// type or a pattern), an interpolated literal and an effect parameter's bound (`handler
/// H<E: effect>`). A form that calls std by a name's meaning alone needs a key too; test one in a
/// program that writes nothing else, since an `f"…"` loads enough std to hide a missing one.
pub(crate) fn trigger(node: &Node, token: &Token, src: &str) -> Option<&'static str> {
    let text = token.text(src);
    Some(match (node.kind, token.kind) {
        (K::ExprBinary, TokenKind::Sym(Sym::EqEq | Sym::Ne)) if !builtin_comparison(node, true) => {
            "=="
        }
        (K::PatternAlt, TokenKind::Str | TokenKind::ByteStr) => "==",
        (K::Const, TokenKind::Sym(Sym::Colon)) if text_const(node, src) => "==",
        (K::ExprBinary, TokenKind::Sym(Sym::Lt | Sym::Gt | Sym::Le | Sym::Ge))
            if !builtin_comparison(node, false) =>
        {
            "<"
        }
        // `x in lo..hi` compares `x` with each end (parse/build/chain.rs) and makes no range.
        (K::ExprIn, TokenKind::Kw) if !builtin_comparison(node, false) => "<",
        (K::ExprIn, TokenKind::Sym(Sym::DotDot | Sym::DotDotEq)) => return None,
        (
            K::IndexArg | K::ExprIndex | K::ExprArray | K::ExprArrayList | K::Pattern,
            TokenKind::Sym(Sym::LBracket),
        ) => "[",
        // A counted `for` over a range is a Core W loop (control.rs `lower_for`), which calls
        // nothing of std, and its `..` is its own separator, no range value.
        (K::ExprFor, TokenKind::Sym(Sym::DotDot | Sym::DotDotEq)) => return None,
        (K::ExprFor, TokenKind::Kw) if text != "for" || counted(node) => return None,
        (_, TokenKind::Sym(Sym::DotDot | Sym::DotDotEq)) => "..",
        (K::ExprFor, TokenKind::Kw) => "for",
        // A closure-trait bound `F: Fn(A) -> R`, whose one keyword is a `Fn` no identifier writes.
        (K::FnBound, TokenKind::Kw) => "Fn",
        (K::ExprTuple | K::PatternAlt | K::Ty, TokenKind::Sym(Sym::LParen)) if tuple(node) => "(",
        (_, TokenKind::Interp(_)) => "f\"",
        (K::TBound, TokenKind::Kw) if text == "effect" => "<effect>",
        _ => return None,
    })
}

/// Whether `const` `node` is of type `Str` or `&[u8]`, whose value as a pattern
/// (`pattern/constant.rs`) is a string literal's.
fn text_const(node: &Node, src: &str) -> bool {
    let mut ty = String::new();
    if let Some(t) = node.child_node(K::Ty) {
        t.each_token(&mut |t| {
            if !t.is_trivia() {
                ty.push_str(t.text(src));
            }
        });
    }
    matches!(ty.trim_matches(['(', ')']), "Str" | "&[u8]")
}

/// Whether comparison `node` is one Core W makes itself, whatever the other operand's type
/// (src/surface/lower/expr/compare.rs, `Compared::Number` and `Compared::Bool`): an operand is
/// an integer, byte, `char` or float literal, negated or not, or for `==` and `!=` (`eq`) a
/// `Bool` one. An operand of another type than the literal's is an error, which names no trait.
fn builtin_comparison(node: &Node, eq: bool) -> bool {
    fn literal(n: &Node, eq: bool) -> bool {
        match n.kind {
            K::ExprLit => n.tokens().next().is_some_and(|t| match t.kind {
                TokenKind::Int(..) | TokenKind::Char(_) | TokenKind::Float(_) => true,
                // `true` and `false`, the literals the parser makes keywords.
                TokenKind::Kw => eq,
                _ => false,
            }),
            K::ExprUnary => {
                let minus = n.tokens().next().map(|t| t.kind) == Some(TokenKind::Sym(Sym::Minus));
                minus && n.child_nodes().next().is_some_and(|l| literal(l, false))
            }
            _ => false,
        }
    }
    let mut operands = node.child_nodes();
    if node.kind == K::ExprIn {
        // `x` meets each end: a literal `x`, or two literal ends.
        return operands.next().is_some_and(|x| literal(x, eq)) || operands.all(|e| literal(e, eq));
    }
    operands.any(|operand| literal(operand, eq))
}

/// A lockstep counter also has `..`, but its companion still needs std's element borrow.
fn counted(node: &Node) -> bool {
    let mut range = false;
    for t in node.tokens() {
        match t.kind {
            TokenKind::Sym(Sym::Comma) => return false,
            TokenKind::Sym(Sym::DotDot | Sym::DotDotEq) => range = true,
            _ => {}
        }
    }
    range
}

/// Whether expression, type or pattern `node`, whose own tokens hold a `(`, is a tuple
/// (`std::tuple`'s `TupleN`): one opening with `(` (an `ExprTuple` always does), but a type so
/// written with no `,` (`()`, `(T)`), which is no tuple.
fn tuple(node: &Node) -> bool {
    let mut toks = node.tokens();
    let opens = toks
        .next()
        .is_some_and(|t| t.kind == TokenKind::Sym(Sym::LParen));
    match node.kind {
        K::Ty => opens && toks.any(|t| t.kind == TokenKind::Sym(Sym::Comma)),
        _ => opens,
    }
}

/// A top-level part of a std file, by how a program reaches it.
enum Part {
    /// A function, inherent method or const: by its name.
    Named(&'static str),
    /// An impl of a trait one of the file's lazy lines gates: by that line.
    Gated(&'static GatedTrait),
    /// Anything else (a type, another trait impl, a handler, an inherent impl's head): always.
    Fixed,
}

/// What of a std file reaches a lazy `use` line of it.
#[derive(Debug, PartialEq)]
pub(crate) struct Reach {
    /// The functions, inherent methods and consts that reach it: each whose text names one of
    /// the line's imports or an item already found.
    pub items: FxSet<&'static str>,
}

/// What of the std file of module `module` (its name within std; tree `root`, text `src`,
/// `use` lines `uses`) reaches a `use` line of it importing `imports`; `None` when a part that
/// is always there reaches it: the line is then needed whatever a program names. `gated` is
/// told each trait whose impl in the file, gated by one of its lazy lines, reaches it (an impl
/// kept by that line needs this one too: `tests::lazy_lines_are_reached_by_names_only`).
pub(crate) fn reaching(
    root: &Node,
    src: &'static str,
    uses: &[ast::Use],
    module: &str,
    imports: &[&str],
    mut gated: impl FnMut(&'static GatedTrait),
) -> Option<Reach> {
    // Each part of the file with how a program reaches it, and the identifiers it writes.
    let mut parts: Vec<(Part, FxSet<&'static str>)> = Vec::new();
    let idents = |n: &Node| {
        let mut out = FxSet::default();
        let mut declared = false;
        n.each_token(&mut |t| match t.kind {
            // The name a `fn` declares, an impl's `next`, is no use of another item's.
            TokenKind::Ident if !declared => _ = out.insert(t.text(src)),
            TokenKind::Ident => declared = false,
            TokenKind::Kw => declared = t.text(src) == "fn",
            _ => {}
        });
        out
    };
    let named = |n: &Node| {
        (n.tokens())
            .find(|t| t.kind == TokenKind::Ident)
            .map_or(Part::Fixed, |t| Part::Named(t.text(src)))
    };
    for n in root.child_nodes() {
        match n.kind {
            K::Use => {}
            K::Fn | K::Const => parts.push((named(n), idents(n))),
            // An inherent impl's own tokens are `impl` and its braces: its type, parameters
            // and members are nodes (`parse::impl_decl`). Its head is part of each member, so a
            // head reaching a line (a bound `E: Debug`) makes every member reach it, and an impl
            // whose members are all dropped is dropped whole (`drop_items`); a head with no
            // member is always there.
            K::Impl
                if [K::ImplTrait, K::ImplName, K::ImplAlias]
                    .iter()
                    .all(|&k| n.child_node(k).is_none()) =>
            {
                let mut head = FxSet::default();
                let mut members = Vec::new();
                for m in n.child_nodes() {
                    match m.kind {
                        K::ImplMethod | K::Const => members.push((named(m), idents(m))),
                        _ => head.extend(idents(m)),
                    }
                }
                if members.is_empty() {
                    parts.push((Part::Fixed, head));
                } else {
                    for (part, mut ids) in members {
                        ids.extend(&head);
                        parts.push((part, ids));
                    }
                }
            }
            // A trait impl (not a named one) of a trait one of the file's lazy lines gates.
            K::Impl if n.child_node(K::ImplName).is_none() => {
                let gate = (n.child_node(K::ImplTrait))
                    .and_then(|t| t.child_node(K::QualName))
                    .and_then(|q| {
                        let segs = || {
                            (q.tokens().filter(|t| t.kind == TokenKind::Ident)).map(|t| t.text(src))
                        };
                        let n = segs().count();
                        gated_trait(uses, segs().take(n.saturating_sub(1)), segs().next_back()?)
                    })
                    .filter(|g| (LAZY_STD_USES.iter()).any(|&(m, k)| m == module && k == g.module));
                parts.push((gate.map_or(Part::Fixed, Part::Gated), idents(n)));
            }
            _ => parts.push((Part::Fixed, idents(n))),
        }
    }
    let mut reach = Reach {
        items: FxSet::default(),
    };
    loop {
        let mut grew = false;
        for (part, ids) in &parts {
            let reaches = imports.iter().any(|i| ids.contains(i))
                || ids.iter().any(|i| reach.items.contains(i));
            if !reaches {
                continue;
            }
            match *part {
                Part::Named(n) => grew |= reach.items.insert(n),
                Part::Gated(g) => gated(g),
                Part::Fixed => return None,
            }
        }
        if !grew {
            return Some(reach);
        }
    }
}

/// A lazy `use` line of a loaded std file: what reaches it and what it gates.
pub(crate) struct Line {
    /// What of the file reaches it.
    pub reach: Reach,
    /// The traits whose impls it gates, with their methods: a program writing one follows it.
    pub traits: &'static [GatedTrait],
}

/// The gated traits of std module `module` (its name within std): a sorted run of
/// `GATED_TRAITS`.
fn gated_of(module: &str) -> &'static [GatedTrait] {
    let lo = GATED_TRAITS.partition_point(|g| g.module < module);
    let hi = GATED_TRAITS.partition_point(|g| g.module <= module);
    &GATED_TRAITS[lo..hi]
}

/// The lazy line `key` of the std file of module `module` (its name within std), tree `root`,
/// text `src` and syntax `file`; `None` when a part that is always there reaches it. A line
/// gates the impls of its module's gated traits, however the impl writes the trait's path.
pub(crate) fn line(
    root: &Node,
    src: &'static str,
    file: &ast::File,
    module: &str,
    key: &str,
) -> Option<Line> {
    let names = (file.uses.iter())
        .find(|u| u.path.len() == 1 && u.path[0].name == key)
        .map(imports)
        .unwrap_or_default();
    let reach = reaching(root, src, &file.uses, module, &names, |_| {})?;
    Some(Line {
        reach,
        traits: gated_of(key),
    })
}

/// The names `use` line `u` binds in its file: its list's, its item's, or its module's, each by
/// its alias where it has one.
pub(crate) fn imports(u: &ast::Use) -> Vec<&str> {
    match &u.names {
        ast::UseNames::List(names) => names.iter().map(|n| n.bound().name.as_str()).collect(),
        ast::UseNames::One(n) => vec![n.bound().name.as_str()],
        ast::UseNames::Module(Some(alias)) => vec![alias.name.as_str()],
        ast::UseNames::Module(None) => u.path.last().map(|p| p.name.as_str()).into_iter().collect(),
    }
}

/// `file` without its `use` line of path `key`, the items `dropped` names and its impls of the
/// traits `gated` (however the impl writes the trait's path): what it is to a program that names none of them and calls none of those
/// impls. `dropped` is `reaching`'s, so no other part of the file (a trait impl's method
/// included) is named by one of them, and a gated impl reaching the line is dropped with it, as
/// is an inherent impl all of whose members are dropped (its head may name the line's items).
pub(crate) fn drop_items(
    file: &mut ast::File,
    key: &[String],
    dropped: &FxSet<&str>,
    gated: &[GatedTrait],
) {
    let kept = |name: &ast::Ident| !dropped.contains(name.name.as_str());
    let uses = &file.uses;
    file.items.retain(|i| match &i.kind {
        ast::ItemKind::Fn(f) => kept(&f.name),
        ast::ItemKind::Const(c) => kept(&c.name),
        ast::ItemKind::Impl(imp) if imp.name.is_none() => match &imp.trait_ {
            Some((t, _)) => {
                let prefix = t.module.iter().map(|m| m.name.as_str());
                !gated_trait(uses, prefix, &t.name.name).is_some_and(|g| gated.contains(g))
            }
            None => {
                let mut members = (imp.methods.iter().map(|(_, f)| &f.name))
                    .chain(imp.consts.iter().map(|(_, c)| &c.name))
                    .peekable();
                members.peek().is_none() || members.any(kept)
            }
        },
        _ => true,
    });
    file.uses
        .retain(|u| !u.path.iter().map(|p| &p.name).eq(key.iter()));
    for i in &mut file.items {
        if let ast::ItemKind::Impl(imp) = &mut i.kind {
            imp.methods.retain(|(_, f)| kept(&f.name));
            imp.consts.retain(|(_, c)| kept(&c.name));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::surface::read::parse;
    use crate::syntax::FileId;
    use std::collections::HashSet;

    fn tree(src: &str) -> Node {
        let (node, errors) = parse::parse(FileId::ENTRY, src);
        assert!(errors.is_empty(), "{errors:?}");
        node
    }

    fn sorted<'a>(set: impl IntoIterator<Item = &'a str>) -> Vec<&'a str> {
        let mut v: Vec<&str> = set.into_iter().collect();
        v.sort_unstable();
        v
    }

    /// A parenthesised callee of a struct type asks only the closure traits the program loaded
    /// whether they resolve at it, whatever other trait declaring `call` it loaded: one std left
    /// out is no lookup (an elaboration panic the parser sweep found on a mutant of
    /// A-dyn-hof-field; decision 12600).
    #[test]
    fn callee_of_a_struct_type_asks_only_loaded_closure_traits() {
        let src = "trait Call {\n    fn call(&self) -> Int;\n}\n\nstruct Bus {\n    on: B_x<dyn Fn(Int) -> Int>,\n}\n\n\
                   fn main() -> Int with Alloc {\n    let b = Bus { on: |x| x +% 1 };\n    (b.on)(41)\n}\n";
        let mut sources = crate::syntax::SourceMap::default();
        let std = crate::package::Std(&crate::surface::NoFiles);
        let (_, out) =
            crate::surface::elaborate("t.weir", src, &std, &mut sources, Default::default());
        assert!(out.is_err());
    }

    /// The items reaching a line are its importers and, transitively, what names them; a
    /// part reached by no name of its own (a trait impl, a type, the head of an impl with no
    /// member) makes the line needed whatever is named, but an impl of a trait a lazy line of
    /// the file gates, which that line keeps or drops. An inherent impl's head is part of each
    /// member, so a head reaching the line makes every member reach it.
    #[test]
    fn reaching_follows_names_and_refuses_other_parts() {
        const SRC: &str = "use m::{f, T};\nfn z() -> Int { d() }\n\
            impl char {\n    pub fn a(self) -> Int { f(self) }\n    pub fn b(self) -> Int { self.a() }\n    pub fn c(self) -> Int { 1 }\n    pub const K: Int = a;\n}\n\
            fn d() -> Int { b('x') }\nfn e() -> Int { 0 }\nconst G: Int = 1;\n";
        let got = reach(SRC, "map", &["f"]).expect("only named items reach `f`");
        assert_eq!(sorted(got.0.items), ["K", "a", "b", "d", "z"]);
        assert!(got.1.is_empty());
        assert!(
            reach(SRC, "map", &["nothing"])
                .expect("none")
                .0
                .items
                .is_empty()
        );
        for src in [
            "use m::{f};\nimpl Tr for char {\n    fn a(self) -> Int { f(self) }\n}\n",
            "use m::{T};\nstruct S { t: T }\n",
            "use m::{T};\nimpl T {\n}\n",
            "use m::{f};\nfn a() -> Int { f() }\nimpl Tr for char {\n    fn b(self) -> Int { a() }\n}\n",
            // A named impl of a gated trait is no gated impl.
            "use debug::{f, Debug};\nimpl H Debug for char {\n    fn a(self) -> Int { f(self) }\n}\n",
            // A method that calls what it is named like.
            "use m::{f};\nfn a() -> Int { f() }\nimpl Tr for char {\n    fn a(self) -> Int { a() }\n}\n",
            // Nor is an impl of another module's trait of a gated trait's name.
            "use m::{f, Debug};\nimpl Debug for char {\n    fn a(self) -> Int { f(self) }\n}\n",
        ] {
            let imports = if src.contains("{T}") { ["T"] } else { ["f"] };
            assert_eq!(reach(src, "map", &imports), None, "{src}");
        }
        // An impl's method named like an item that reaches the line does not reach it.
        const LIKE: &str = "use m::{f};\nfn a() -> Int { f() }\nimpl Tr for char {\n    fn a(self) -> Int { 1 }\n}\n";
        let got = reach(LIKE, "map", &["f"]).expect("the impl names nothing of the line");
        assert_eq!(sorted(got.0.items), ["a"]);
        // `impl<E: T>`'s head reaches `T`, so each member does, and what names one of them.
        const HEAD: &str = "use m::{T};\nimpl<E: T> S<E> {\n    pub fn a(self) -> Int { 1 }\n    pub const K: Int = 1;\n}\n\
            impl S {\n    pub fn b(self) -> Int { 2 }\n}\nfn c() -> Int { a() }\n";
        let got = reach(HEAD, "map", &["T"]).expect("members reach through the head");
        assert_eq!(sorted(got.0.items), ["K", "a", "c"]);
        // Impls of `Debug` and `Display`, which `std::map`'s lines to `std::debug` and
        // `std::string` gate (bare, aliased, by a sibling's path), reach `f` through `h`; the
        // derived one reaches the debug line's own imports only. A module with no lazy line
        // gates none of them.
        const GATED: &str = "use debug::{Debug, D, Debug as Dbg};\nuse string::{f};\nfn h() -> Int { f() }\n\
            impl Debug for char {\n    fn a(self) -> Int { h() }\n}\n\
            impl string::Display for Int {\n    fn b(self) -> Int { f() }\n}\nimpl Dbg for Int = D;\n";
        let got = reach(GATED, "map", &["f"]).expect("gated impls");
        assert_eq!(sorted(got.0.items), ["h"]);
        assert_eq!(sorted(got.1), ["Debug", "Display"]);
        let got = reach(GATED, "map", &["Debug", "D", "Dbg"]).expect("gated impls");
        assert!(got.0.items.is_empty());
        assert_eq!(sorted(got.1), ["Debug"]);
        assert_eq!(reach(GATED, "cmp", &["f"]), None);
    }

    /// `reaching` over `src` as the file of std module `module`, with the gated traits whose
    /// impls reach the line, by name.
    fn reach(
        src: &'static str,
        module: &str,
        imports: &[&str],
    ) -> Option<(Reach, HashSet<&'static str>)> {
        let node = tree(src);
        let file = parse::build(FileId::ENTRY, src, &node).expect("builds");
        let mut gated = HashSet::new();
        let reach = reaching(&node, src, &file.uses, module, imports, |g| {
            gated.insert(g.name);
        })?;
        Some((reach, gated))
    }

    #[test]
    fn prelude_names_reads_the_types_entries() {
        let iface = "# header\npub fn char__is_ascii(__self: char) -> Bool\n\n\
            pub fn Option__and<T, U>(__self: Option<T>) -> Option<U>\n\
            pub const ExitCode__SUCCESS: ExitCode = ExitCode { code: 0 }\n\
            pub const fn ExitCode__from(code: u8) -> ExitCode\n\
            pub fn chars__x(__self: char) -> Bool\npub fn catch__std__result(f: Int) -> Int\n";
        let of = |ty: &str| {
            (prelude_names(iface).filter(|&(t, ..)| t == ty))
                .map(|(_, n, k)| (n, k))
                .collect::<Vec<_>>()
        };
        assert_eq!(of("char"), [("is_ascii", false)]);
        assert_eq!(of("Option"), [("and", false)]);
        assert_eq!(of("ExitCode"), [("SUCCESS", true), ("from", true)]);
        assert!(of("Result").is_empty());
        assert_eq!(of("chars"), [("x", false)]);
    }

    /// A const is named by its type's path only, trivia between the segments allowed: not by
    /// its bare name, another type's path, nor a comment or a literal. Identifiers name;
    /// comments and literals do not.
    #[test]
    fn written_reads_identifiers_and_type_paths_only() {
        let src = "// f64::PI\nfn f<E>(e: E) -> u64 {\n    let s = \"f64::MAX\"; let x = u64::MAX; \
            let p = f64 :: /* c */ PI; let m = MAX; f32::EPSILON\n}\n";
        let paths = [
            ("f64", "PI"),
            ("f64", "MAX"),
            ("f64", "E"),
            ("f32", "EPSILON"),
        ];
        let mut out = Written::default();
        written(&tree(src), src, &paths, &mut out);
        let mut got: Vec<_> = out.consts.into_iter().collect();
        got.sort_unstable();
        assert_eq!(got, [("f32", "EPSILON"), ("f64", "PI")]);
        let src = "// is_ascii\nfn main() -> Int {\n    let s = \"chars\"; let b = b\"len\"; is_some\n}\n";
        let mut out = Written::default();
        written(&tree(src), src, &[], &mut out);
        let mut all: Vec<&str> = out.idents.iter().map(|n| &**n).collect();
        all.sort_unstable();
        assert_eq!(all, ["Int", "b", "is_some", "main", "s"]);
    }

    /// The std modules loading std module `module` loads whatever a program names: the closure
    /// of its files' `use` lines but the lazy ones.
    fn eager_closure(module: &str) -> HashSet<String> {
        let mut seen = HashSet::new();
        let mut todo = vec![module.to_string()];
        while let Some(m) = todo.pop() {
            let path = std::path::Path::new(crate::stdlib::ROOT).join(format!("{m}.weir"));
            let Some(src) = crate::stdlib::file(&path) else {
                continue;
            };
            if !seen.insert(m.clone()) {
                continue;
            }
            let file = parse::build(FileId::ENTRY, src, &tree(src)).expect("builds");
            for u in &file.uses {
                let key = u.path.first().map(|p| p.name.as_str()).unwrap_or_default();
                if !LAZY_STD_USES.contains(&(m.as_str(), key)) {
                    todo.push(key.to_string());
                }
            }
        }
        seen
    }

    /// Each line of `LAZY_STD_USES` is in its file, only named items and gated impls reach
    /// it, and no other std file imports an item that reaches it, so only files outside std
    /// are read for those names (a std file may `use` the line's file for its other items, as
    /// most `use` `std::string`). A gated impl of another lazy line of the file that reaches
    /// it is gated by a module that loads its module, so whenever that impl is kept the line
    /// is followed too (its module is loaded another way).
    #[test]
    fn lazy_lines_are_reached_by_names_only() {
        for (module, key) in LAZY_STD_USES {
            let rel = format!("{module}.weir");
            let path = std::path::Path::new(crate::stdlib::ROOT).join(&rel);
            let src = crate::stdlib::file(&path).expect("a std file");
            let node = tree(src);
            let file = parse::build(FileId::ENTRY, src, &node).expect("builds");
            let names = (file.uses.iter())
                .find(|u| u.path.len() == 1 && u.path[0].name == *key)
                .map(imports)
                .unwrap_or_default();
            let mut gated_by = HashSet::new();
            let Some(reach) = reaching(&node, src, &file.uses, module, &names, |g| {
                gated_by.insert(g.module);
            }) else {
                panic!("{rel}: `use {key}` is reached by a part that is always there")
            };
            assert!(
                !reach.items.is_empty() || !gated_by.is_empty(),
                "{rel}: nothing reaches `use {key}`"
            );
            for &other in &gated_by {
                assert!(
                    other == *key || eager_closure(other).contains(*key),
                    "{rel}: an impl `use {other}` gates reaches `use {key}`, which loading `std::{other}` does not load"
                );
            }
            for (other, text) in crate::stdlib::FILES {
                if !other.ends_with(".weir") || other.ends_with(&rel) {
                    continue;
                }
                // A method a std file calls by name is not checked here: a program that loads
                // that file and names none of the line's items drops it, and the file's own
                // tests in tests/std/ then fail to elaborate.
                let other_node = tree(text);
                let other_file = parse::build(FileId::ENTRY, text, &other_node).expect("builds");
                for u in &other_file.uses {
                    if u.path.first().map(|p| p.name.as_str()) != Some(*module) {
                        continue;
                    }
                    let named: Vec<&str> = imports(u);
                    assert!(
                        !named.iter().any(|n| reach.items.contains(n)),
                        "{other} imports an item of {rel} that reaches its lazy line, so its names would need reading"
                    );
                }
            }
        }
    }

    /// Each gated trait is declared in its module with exactly the methods `GATED_TRAITS`
    /// lists, required and provided, so a program calling one names one of them; the table is
    /// sorted by module, as `gated_of` reads it.
    #[test]
    fn gated_traits_list_their_methods() {
        assert!(GATED_TRAITS.is_sorted_by_key(|g| g.module));
        let names = |m: &str| gated_of(m).iter().map(|g| g.name).collect::<Vec<_>>();
        assert_eq!(names("codec"), ["Decode", "Encode"]);
        assert_eq!(names("debug"), ["Debug"]);
        assert!(names("cmp").is_empty() && names("zzz").is_empty());
        for GatedTrait {
            module,
            name,
            methods,
        } in GATED_TRAITS
        {
            let path = std::path::Path::new(crate::stdlib::ROOT).join(format!("{module}.weir"));
            let src = crate::stdlib::file(&path).expect("a std file");
            let file = parse::build(FileId::ENTRY, src, &tree(src)).expect("builds");
            let trait_ = (file.items.iter())
                .find_map(|i| match &i.kind {
                    ast::ItemKind::Trait(t) if t.name.name == *name => Some(t),
                    _ => None,
                })
                .expect("the trait");
            let mut declared: Vec<&str> = (trait_.methods.iter())
                .map(|m| m.name.name.as_str())
                .chain(trait_.provided.iter().map(|f| f.name.name.as_str()))
                .collect();
            declared.sort_unstable();
            assert_eq!(declared, *methods, "std::{module}::{name}");
        }
    }

    /// No std module declares or imports another trait under a gated trait's name, and each
    /// impl in std whose trait path ends in one resolves to that gated trait: a gated trait is
    /// known by its module and name, so an impl of a namesake would otherwise be kept, or one
    /// of the gated trait written another way dropped never.
    #[test]
    fn gated_trait_names_are_their_traits_alone() {
        let gated = |n: &str| GATED_TRAITS.iter().find(|g| g.name == n);
        for (rel, src) in crate::stdlib::FILES {
            let Some(module) = rel.strip_suffix(".weir") else {
                continue;
            };
            let file = parse::build(FileId::ENTRY, src, &tree(src)).expect("builds");
            for u in &file.uses {
                let names = match &u.names {
                    ast::UseNames::List(ns) => ns.as_slice(),
                    ast::UseNames::One(n) => std::slice::from_ref(n),
                    ast::UseNames::Module(_) => &[],
                };
                for n in names {
                    if gated(&n.name.name).is_none() && gated(&n.bound().name).is_none() {
                        continue;
                    }
                    let g = gated_trait(&file.uses, std::iter::empty(), &n.bound().name);
                    assert!(
                        g.is_some_and(|g| g.name == n.name.name),
                        "{rel} imports `{}` as `{}`, which is not a gated trait under its name",
                        n.name.name,
                        n.bound().name
                    );
                }
            }
            for i in &file.items {
                match &i.kind {
                    ast::ItemKind::Trait(t) => {
                        if let Some(g) = gated(&t.name.name) {
                            assert_eq!(g.module, module, "{rel} declares a `{}`", t.name.name);
                        }
                    }
                    ast::ItemKind::Impl(imp) => {
                        let Some((t, _)) = &imp.trait_ else { continue };
                        let Some(g) = gated(&t.name.name) else {
                            continue;
                        };
                        if g.module == module {
                            continue;
                        }
                        let prefix = t.module.iter().map(|m| m.name.as_str());
                        assert_eq!(
                            gated_trait(&file.uses, prefix, &t.name.name),
                            Some(g),
                            "{rel}: an impl of `{t}` is not one of `std::{}::{}`",
                            g.module,
                            g.name
                        );
                    }
                    _ => {}
                }
            }
        }
    }

    #[test]
    fn lines_bind_and_drop() {
        let src = "use debug::{f, g, Debug};\nuse n::h;\nuse o;\nimpl char {\n    pub fn a(self) -> Int { 1 }\n    pub fn c(self) -> Int { 2 }\n    pub const K: Int = 1;\n}\nfn d() -> Int { 0 }\nconst G: Int = 1;\nfn e() -> Int { 0 }\n\
            impl Debug for Int {\n    fn t(self) -> Int { 0 }\n}\nimpl debug::Debug for char = H;\nimpl H Debug for Bool {\n    fn t(self) -> Int { 0 }\n}\nimpl Display for Int {\n    fn s(self) -> Int { 0 }\n}\n\
            impl<E: Debug> S<E> {\n    pub fn u(self) -> Int { 0 }\n    pub const V: Int = 0;\n}\nimpl Bool {\n}\n";
        let node = tree(src);
        let mut file = parse::build(FileId::ENTRY, src, &node).expect("builds");
        let binds: Vec<Vec<&str>> = file.uses.iter().map(imports).collect();
        assert_eq!(binds, [vec!["f", "g", "Debug"], vec!["h"], vec!["o"]]);
        let key = ["debug".to_string()];
        assert_eq!(
            lazy_use(&["std".into(), "char".into()], &["unicode".into()]),
            Some("unicode")
        );
        assert_eq!(
            lazy_use(&["std".into(), "str".into()], &["string".into()]),
            Some("string")
        );
        assert_eq!(
            lazy_use(&["std".into(), "char".into()], &["m".into()]),
            None
        );
        assert_eq!(lazy_use(&["char".into()], &["unicode".into()]), None);
        drop_items(
            &mut file,
            &key,
            &["a", "K", "d", "G", "u", "V"].into_iter().collect(),
            gated_of("debug"),
        );
        let uses: Vec<&str> = file.uses.iter().map(|u| u.path[0].name.as_str()).collect();
        assert_eq!(uses, ["n", "o"]);
        let mut left = Vec::new();
        for i in &file.items {
            match &i.kind {
                ast::ItemKind::Fn(f) => left.push(f.name.name.clone()),
                ast::ItemKind::Const(c) => left.push(c.name.name.clone()),
                ast::ItemKind::Impl(imp) => {
                    if imp.trait_.is_none() {
                        left.push("impl".to_string());
                    }
                    left.extend(imp.methods.iter().map(|(_, f)| f.name.name.clone()));
                    left.extend(imp.consts.iter().map(|(_, c)| c.name.name.clone()));
                }
                _ => {}
            }
        }
        // The gated impls of `Debug` are gone, the named one and the impl of a `Display` this
        // file does not import from `std::string` stay; so is the inherent impl whose members
        // are all dropped, and one with none stays.
        assert_eq!(left, ["impl", "c", "e", "t", "s", "impl"]);
    }

    /// Exactly which std modules a program parses, and whether `std::char`'s items over
    /// `std::unicode` are elaborated, by the names it writes (decision 8700): a prelude-type
    /// module when a file outside std names a method or const of its type, or a `use` line
    /// (the program's or a loaded std module's) loads it; `std::char`'s line to `std::unicode`
    /// when a name reaches it or `std::unicode` is loaded another way. A comment or a literal
    /// names nothing. With `StdLoad::Whole`, every prelude-type module and the line.
    #[test]
    fn std_loads_what_the_program_names() {
        use crate::surface::{LoadOptions, NoFiles, StdLoad};
        let load = |src: &str, std: StdLoad| -> (Vec<String>, bool) {
            let opts = LoadOptions {
                std,
                ..LoadOptions::default()
            };
            let an = crate::Analysis::load("t.weir", src, &NoFiles, opts);
            let program = match an.program() {
                Ok(p) => p,
                Err(e) => panic!("{src}: {}", an.sources().show(e)),
            };
            let files = &an.elaboration().expect("elaborated").files;
            let mut std: Vec<String> = (files.iter())
                .filter(|f| f.module.first().map(String::as_str) == Some(crate::stdlib::NAME))
                .map(|f| f.module[1..].join("::"))
                .collect();
            std.sort_unstable();
            // Elaborated: lowered, or left out as unreached (surface.md §11, decision 11040).
            let unicode_methods = (program.fns.iter()).any(|f| f.name == "char__is_alphabetic")
                || program.unreached.names.contains("char__is_alphabetic");
            (std, unicode_methods)
        };
        // What `std::slice`, `std::cmp` and `std::tuple` load, which every program loads.
        let implicit = [
            "buf", "clone", "cmp", "fun", "iter", "lend", "raw", "slice", "tuple",
        ];
        let main = |body: &str| format!("fn main() -> Int {{\n    {body}\n}}\n");
        let cases: [(String, &[&str]); 45] = [
            (main("0"), &[]),
            // A name after `.` loads `std::bytes` only when it is one of its methods of a byte
            // view: `range` is none (`route::byte_method`).
            (
                format!(
                    "struct P {{\n    range: Int,\n}}\n{}",
                    main("let p = P { range: 2 }; p.range")
                ),
                &[],
            ),
            // The integer types' methods are `std::num`'s, the floats' `std::math`'s; a
            // literal receiver names them as a typed one does.
            (
                main("let x: u8 = 3; Int::from(x.wrapping_pow(2))"),
                &["num"],
            ),
            (main("let d = 7.abs_diff(3); 0"), &["num"]),
            (main("let s = 2.0.sin(); 0"), &["math"]),
            (main("let p = f64::PI; 0"), &["math"]),
            // A const is named by its type's path: `u64::MAX` is no `f64::MAX`, and a type
            // parameter `E` is no `f64::E`; a built-in float method names neither module.
            (main("let m = u64::MAX; 0"), &[]),
            (
                format!("fn f<E>(e: E) -> Int {{ 0 }}\n{}", main("f(1)")),
                &[],
            ),
            (main("let x = 1.5; if x.is_nan() { 1 } else { 0 }"), &[]),
            (
                format!("// 'a'.is_alphabetic(), \"x\".chars()\n{}", main("0")),
                &[],
            ),
            (main("let s = \"o.is_some() is_ascii\"; 0"), &[]),
            (main("let s = b\"is_alphabetic\"; 0"), &[]),
            (main("if 'a'.len_utf8() == 1 { 1 } else { 0 }"), &["char"]),
            // `is_ascii` is `std::bytes`' too: a method's name is all that is read.
            (
                main("if 'a'.is_ascii() { 1 } else { 0 }"),
                &["bytes", "char", "default", "num", "option", "scan", "utf8"],
            ),
            (
                main("if 'a'.is_alphabetic() { 1 } else { 0 }"),
                &["char", "unicode"],
            ),
            (
                main("let is_lowercase = 1; is_lowercase"),
                &["char", "unicode"],
            ),
            // `std::option` and `std::result` load `std::default` (their `Default` impls).
            (
                main("let o: Option<Int> = None; if o.is_none() { 1 } else { 0 }"),
                &["default", "option"],
            ),
            // `unwrap_or` is a method of both: the name loads both modules.
            (
                main("let r: Result<Int, Int> = Ok(1); r.unwrap_or(0)"),
                &["default", "option", "result"],
            ),
            (
                main("let r: Result<Int, Int> = Ok(1); if r.is_ok() { 1 } else { 0 }"),
                &["default", "result"],
            ),
            // `unwrap` shows the error by `Debug`: the name follows `std::result`'s lazy lines.
            (
                "fn main() -> Int with Panic {\n    let r: Result<Int, Int> = Ok(1); r.unwrap()\n}\n"
                    .to_string(),
                &[
                    "bytes", "debug", "default", "option", "result", "scan", "str", "string",
                    "utf8",
                ],
            ),
            (main("let c = \"ab\".chars(); 0"), &["str"]),
            (
                "fn main() -> ExitCode { ExitCode::SUCCESS }\n".to_string(),
                &["process"],
            ),
            (
                format!("use std::option;\n{}", main("0")),
                &["default", "option"],
            ),
            // `is_numeric` is `char`'s too, and `std::unicode` is loaded: the line is followed.
            (
                format!(
                    "use std::unicode::{{is_numeric}};\n{}",
                    main("if is_numeric('1') { 1 } else { 0 }")
                ),
                &["char", "unicode"],
            ),
            // `std::unicode` loaded by a name `char` does not have.
            (
                format!("use std::unicode::{{CaseMapping}};\n{}", main("0")),
                &["unicode"],
            ),
            (
                format!(
                    "use std::unicode::{{CaseMapping}};\n{}",
                    main("if 'a'.len_utf8() == 1 { 1 } else { 0 }")
                ),
                &["char", "unicode"],
            ),
            // `std::string`'s own `use` lines load `std::option`, `std::result` and `std::str`
            // (and its other modules), not `std::char`, nor `std::unicode`, which only its case
            // mappings reach.
            (
                format!("use std::string::{{String}};\n{}", main("0")),
                &[
                    "bytes", "default", "option", "result", "scan", "str", "string", "utf8",
                ],
            ),
            // `Str`'s methods answering a `String` follow `std::str`'s line to `std::string`,
            // and its case mappings the line to `std::unicode`.
            (
                "fn main() -> Int with Alloc {\n    let s = \"ab\".repeat(2); 0\n}\n".to_string(),
                &[
                    "bytes", "default", "option", "result", "scan", "str", "string", "utf8",
                ],
            ),
            (
                "fn main() -> Int with Alloc {\n    let s = \"ab\".to_uppercase(); 0\n}\n"
                    .to_string(),
                &[
                    "bytes", "char", "default", "option", "result", "scan", "str", "string",
                    "unicode", "utf8",
                ],
            ),
            // `Default for Deque` (decision 10592) adds `std::default` alone, which a program
            // naming an `Option` method loads anyway.
            (
                format!("use std::deque::{{Deque}};\n{}", main("0")),
                &["default", "deque"],
            ),
            // `Debug for Xoshiro`, `Op` and `Deque` are in their own modules, behind a lazy
            // `use debug` line: `std::rand` and `std::effect` stay light, and `std::debug`
            // loads none of them.
            (
                format!("use std::rand::{{Xoshiro}};\n{}", main("0")),
                &["device", "rand"],
            ),
            (
                format!("use std::debug::{{Debug}};\n{}", main("0")),
                &[
                    "bytes", "debug", "default", "option", "result", "scan", "str", "string",
                    "utf8",
                ],
            ),
            // A module holding `Debug`, `Display`, `Encode` or `Decode` impls of its own types
            // loads `std::debug`, `std::string` or `std::codec` only for a program that can call
            // them: `std::hex` for `Case`, `std::map` for `HashMap`.
            (
                format!("use std::hex::{{Case}};\n{}", main("0")),
                &["default", "hex", "option", "result"],
            ),
            (
                format!("use std::map::{{HashMap}};\n{}", main("0")),
                &["default", "device", "map", "option", "rand", "result"],
            ),
            // A hole's spec loads `std::debug` only for `?` (decision 10600): neither another
            // spec nor the operator `?` does.
            (
                "fn main() -> Int {\n    let s = f\"{1:x}\"; 0\n}\n".to_string(),
                &[
                    "bytes", "default", "option", "result", "scan", "str", "string", "utf8",
                ],
            ),
            (
                format!(
                    "fn f(o: Option<Int>) -> Option<Int> {{ let x = o?; Some(x) }}\n{}",
                    main("0")
                ),
                &[],
            ),
            (
                "fn main() -> Int {\n    let s = f\"{1:?}\"; 0\n}\n".to_string(),
                &[
                    "bytes", "debug", "default", "option", "result", "scan", "str", "string",
                    "utf8",
                ],
            ),
            // `std::task` loads `std::time` for `Clock`, and with it neither the `Debug` and
            // `Display` impls of `Duration` and `Instant` nor `std::bytes`, which only they and
            // the text methods reach.
            (
                format!("use std::task::{{Tasks}};\n{}", main("0")),
                &[
                    "default", "device", "option", "result", "sched", "task", "time",
                ],
            ),
            // `parse` reaches `std::bytes` alone.
            (
                format!(
                    "use std::time::{{Duration}};\n{}",
                    main("let d = Duration::parse(b\"1s\"); 0")
                ),
                &[
                    "bytes", "default", "device", "option", "result", "scan", "time", "utf8",
                ],
            ),
            // An interpolation loads `std::string`, which follows `Display`'s line and so the
            // one to `std::bytes` its impls reach; `std::debug` stays out.
            (
                "use std::time::{Duration};\nfn main() -> Int {\n    let s = f\"{Duration::ZERO}\"; 0\n}\n"
                    .to_string(),
                &[
                    "bytes", "default", "device", "option", "result", "scan", "str", "string",
                    "time", "utf8",
                ],
            ),
            // `debug`, a method of the gated `Debug`, follows its line, which loads
            // `std::debug` and with it `std::string`.
            (
                format!(
                    "use std::time::{{Duration}};\n{}",
                    main("let debug = 0; debug")
                ),
                &[
                    "bytes", "debug", "default", "device", "option", "result", "scan", "str",
                    "string", "time", "utf8",
                ],
            ),
            // The calendar loads `std::time` and `std::bytes` for its parsers, not its `Debug`
            // and `Display` impls.
            (
                format!("use std::calendar::{{Date}};\n{}", main("0")),
                &[
                    "bytes", "calendar", "default", "device", "option", "result", "scan",
                    "time", "utf8",
                ],
            ),
            // `std::error`'s kinds answer and match with no `std::string` behind them, so
            // `std::fs` and `std::net` load neither `std::io` nor `std::string`, and their path
            // and address text helpers reach `std::bytes` and `std::scan` alone.
            (
                format!("use std::error::{{ErrorKind}};\n{}", main("0")),
                &["error"],
            ),
            (
                format!("use std::fs::{{Fs}};\n{}", main("0")),
                &["default", "device", "error", "fs", "result", "sched"],
            ),
            (
                format!("use std::net::{{Evented}};\n{}", main("0")),
                &[
                    "buf", "default", "device", "error", "fs", "ip", "net", "option", "result",
                    "sched", "task", "time",
                ],
            ),
        ];
        let lazy = [
            "char", "math", "num", "option", "process", "result", "str", "unicode",
        ];
        for (src, named) in &cases {
            let mut expected: Vec<&str> = implicit.iter().chain(*named).copied().collect();
            expected.sort_unstable();
            expected.dedup();
            let (got, unicode_methods) = load(src, StdLoad::Reached);
            assert_eq!(got, expected, "{src}");
            // `char`'s methods over `std::unicode` are there exactly when both modules are.
            let both = ["char", "unicode"]
                .iter()
                .all(|m| got.iter().any(|g| g == m));
            assert_eq!(unicode_methods, both, "{src}");
            let (whole, unicode_methods) = load(src, StdLoad::Whole);
            assert!(
                lazy.iter().all(|m| whole.iter().any(|w| w == m)) && unicode_methods,
                "{src}: {whole:?}"
            );
        }
    }

    /// A Core W file's `use` lines load std as headers when asked, as a surface entry does.
    #[test]
    fn core_w_uses_load_std_headers_when_asked() {
        let src = "use std::slice::{index as slice_index};\n";
        for headers in [false, true] {
            let mut uses = crate::syntax::parse_uses(FileId::USER, src).expect("parses");
            let mut sources = crate::syntax::SourceMap::default();
            let elaborated = crate::surface::elaborate_uses(
                "t.w",
                &mut uses,
                &crate::package::Std(&crate::surface::NoFiles),
                &mut sources,
                headers,
            );
            let Ok((_, committed)) = elaborated else {
                panic!("{headers}: does not elaborate");
            };
            assert_eq!(committed.iter().any(|c| c.header), headers);
        }
    }
}
