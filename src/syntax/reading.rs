//! How a message about a span reads to its author: `rename` rewrites the Core W names and types
//! it quotes into the surface's, and `HERE` into the source text of the span. The one module of
//! `syntax` that uses both the parser and the printer of types; the tables it reads stay in
//! `SourceMap`.

use std::borrow::Cow;

use super::*;

/// In a diagnostic's message, the source text of the span it is about, as written (`rename`):
/// how a message names the user's own expression, which the checker sees only elaborated.
pub const HERE: &str = "\u{1}";

/// `text`, a message about `at`, with every identifier that is a renamed Core W item name
/// replaced by its surface path as `at`'s file writes it (`SourceMap::as_imported`), every
/// capability elaboration generated in `at`'s item by the handler or trait it is an
/// instance of, in a surface program every checker-proved built-in by the operator
/// it was written as and quoted types by their surface spellings, and each `HERE`
/// by the source text `at` covers.
pub fn rename<'a>(sm: &SourceMap, at: Span, text: &'a str) -> Cow<'a, str> {
    let renamed = match resolve_calls(sm, text) {
        Cow::Borrowed(text) => rename_resolved(sm, at, text),
        Cow::Owned(text) => Cow::Owned(rename_resolved(sm, at, &text).into_owned()),
    };
    match resolve_written(sm, &renamed) {
        Some(text) => Cow::Owned(text),
        None => renamed,
    }
}

/// `rename`, every call's mark resolved (`resolve_calls`).
fn rename_resolved<'a>(sm: &SourceMap, at: Span, text: &'a str) -> Cow<'a, str> {
    let args = rename_args(sm, at, text);
    let renamed = match &args {
        Some(t) => Cow::Owned(rename_names(sm, at, t).into_owned()),
        None => rename_names(sm, at, text),
    };
    if !renamed.contains(HERE) {
        return renamed;
    }
    // The expression as written, on one line; a long one is named, not quoted.
    let quoted = (sm
        .slice(sm.shown_span(at))
        .map(|s| s.split_whitespace().collect::<Vec<_>>().join(" ")))
    .filter(|s| !s.is_empty() && s.chars().count() <= 60);
    Cow::Owned(match quoted {
        Some(q) => renamed.replace(HERE, &q),
        None => (renamed.replace(&format!("`{HERE}`"), "this expression"))
            .replace(HERE, "this expression"),
    })
}

/// `text` with its subject `argument {n}`, when that names an argument of a call
/// elaboration generated at `at`, replaced by the construct it stands for (only the
/// subject: a later `argument {n}` is of a call the text names); a scope's end at the
/// `return` of a `?` named as that `?`'s; `None` when there is none.
fn rename_args(sm: &SourceMap, at: Span, text: &str) -> Option<String> {
    sm.generated(at.item).iter().find_map(|g| match g {
        Generated::Arg {
            at: call,
            arg,
            what,
        } => {
            let rest = text.strip_prefix(&format!("argument {arg} "))?;
            sm.same(*call, at).then(|| format!("{what} {rest}"))
        }
        Generated::TryExit { at: exit, returns } => {
            let name = (text.strip_prefix("the scope of `"))
                .and_then(|r| r.strip_suffix("` ends here"))?;
            sm.same(*exit, at)
                .then(|| format!("this `?` returns {returns} here, ending the scope of `{name}`"))
        }
        Generated::Local { .. }
        | Generated::Method { .. }
        | Generated::Callee { .. }
        | Generated::Wrapping { .. }
        | Generated::Lockstep(_) => None,
    })
}

/// Opens a mark of a call's operand or name in a checker's message (`call_arg`, `call_arg_of`,
/// `call_name`), which `rename` resolves; `END` closes it.
const MARK: char = '\u{2}';
const END: char = '\u{3}';

/// `what` of the call at `call`, marked with the call's span.
fn mark(call: Span, what: &str) -> String {
    let file = match call.file {
        FileId::Prelude => 0,
        FileId::User(n) => n + 1,
    };
    format!(
        "{MARK}{file}.{}.{}.{}.{what}{END}",
        call.item.0, call.lo, call.hi
    )
}

/// Argument `n` (from 1) of the call at `call` as a message names it: "argument {n}", but where
/// the call is a call `f(a…)` of a value (`Generated::Callee`), which the checker sees as
/// `f.call(a…)`, its argument 1 is the callee `` `f` `` and argument `n` the written `n - 1`th.
pub fn call_arg(call: Span, n: usize) -> String {
    mark(call, &format!("a{n}"))
}

/// The source text of the expression at `at` as written, on one line, its first 60 characters
/// and `…` where it is longer (`rename`): how a message names code elaboration rewrote (a
/// method call `t.get(&k)`, an indexed receiver `v[i]`, a range `&mut v[0..4]`), which the
/// checker sees only elaborated; `fallback`, which `rename` renames, where the text is not at
/// hand. Resolved after the message's names are renamed, so the author's text is left as
/// written.
pub fn written(at: Span, fallback: &str) -> String {
    mark(at, &format!("{WRITTEN}{fallback}"))
}

/// The kind of a `written` mark, which no identifier starts with, so `rename_names` reads
/// none of it but its fallback.
const WRITTEN: char = '=';

/// `call_arg`, followed by "of" and the call's callee `what` as the checker names it.
pub fn call_arg_of(call: Span, n: usize, what: &str) -> String {
    mark(call, &format!("o{n}.{what}"))
}

/// The callee `name` (as quoted) of the call at `call`: the callee `` `f` `` where the call is
/// a call `f(a…)` of a value (`Generated::Callee`).
pub fn call_name(call: Span, name: &str) -> String {
    mark(call, &format!("c{name}"))
}

/// `text` with each mark of a call's operand or name (`call_arg`, `call_arg_of`, `call_name`)
/// as the author of that call reads it.
fn resolve_calls<'a>(sm: &SourceMap, text: &'a str) -> Cow<'a, str> {
    if !text.contains(MARK) {
        return Cow::Borrowed(text);
    }
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(open) = rest.find(MARK) {
        out.push_str(&rest[..open]);
        let body = &rest[open + MARK.len_utf8()..];
        let close = body.find(END).unwrap_or(body.len());
        match parse_mark(&body[..close]) {
            // Left for `resolve_written`, after renaming.
            (_, what) if what.starts_with(WRITTEN) => {
                out.push(MARK);
                out.push_str(&body[..close]);
                out.push(END);
            }
            (call, what) => out.push_str(&resolve_mark(sm, call, what)),
        }
        rest = body.get(close + END.len_utf8()..).unwrap_or("");
    }
    out.push_str(rest);
    Cow::Owned(out)
}

/// `text` with each `written` mark replaced by the source text of its span, or its fallback;
/// `None` when it has none.
fn resolve_written(sm: &SourceMap, text: &str) -> Option<String> {
    if !text.contains(MARK) {
        return None;
    }
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(open) = rest.find(MARK) {
        out.push_str(&rest[..open]);
        let body = &rest[open + MARK.len_utf8()..];
        let close = body.find(END).unwrap_or(body.len());
        let (at, what) = parse_mark(&body[..close]);
        let fallback = what.strip_prefix(WRITTEN).unwrap_or(what);
        // A construct elaboration expands into calls (a `for` loop's `index_ref(&v, i)`) is no
        // name for one of them: its fallback is.
        let construct = |s: &str| {
            // A generated element borrow can span a whole labelled `for`. Skip its label,
            // but not a character literal used as a receiver.
            let s = s
                .strip_prefix('\'')
                .and_then(|t| t.split_once(':'))
                .filter(|(label, _)| !label.contains('\''))
                .map_or(s, |(_, rest)| rest.trim_start());
            let head = s.split([' ', '\n', '\r', '\t', '{']).next().unwrap_or("");
            matches!(
                head,
                "for" | "while" | "loop" | "if" | "match" | "with" | "unsafe"
            )
        };
        let text = (sm.slice(sm.shown_span(at)))
            .map(str::trim)
            .filter(|s| !s.is_empty() && !construct(s));
        if let Some(t) = text {
            let mut chars = t.chars().map(|c| if c.is_control() { ' ' } else { c });
            out.extend(chars.by_ref().take(60));
            if chars.next().is_some() {
                out.push('…');
            }
        } else {
            out.push_str(fallback);
        }
        rest = body.get(close + END.len_utf8()..).unwrap_or("");
    }
    out.push_str(rest);
    Some(out)
}

/// A mark's body (`mark`): its span and what it stands for.
fn parse_mark(body: &str) -> (Span, &str) {
    let mut parts = body.splitn(5, '.');
    let mut num = || {
        parts
            .next()
            .and_then(|p| p.parse::<u32>().ok())
            .unwrap_or(0)
    };
    let (file, item, lo, hi) = (num(), num(), num(), num());
    let what = parts.next().unwrap_or("");
    let at = Span {
        file: match file {
            0 => FileId::Prelude,
            n => FileId::User(n - 1),
        },
        item: ItemId(item),
        lo,
        hi,
    };
    (at, what)
}

/// One mark's text (`mark`) of the call at `call`, its callee as written where the call is one
/// of a value.
fn resolve_mark(sm: &SourceMap, call: Span, what: &str) -> String {
    let callee = sm.callee_call(call);
    let (kind, rest) = what.split_at(what.len().min(1));
    match (kind, callee) {
        ("c", Some(callee)) => callee.to_string(),
        ("c", None) => rest.to_string(),
        (_, callee) => {
            let (n, of) = match rest.split_once('.') {
                Some((n, of)) => (n, Some(of)),
                None => (rest, None),
            };
            let n: usize = n.parse().unwrap_or(0);
            match (callee, of) {
                (Some(callee), _) if n == 1 => callee.to_string(),
                (Some(callee), Some(_)) => format!("argument {} of {callee}", n.saturating_sub(1)),
                (Some(_), None) => format!("argument {}", n.saturating_sub(1)),
                (None, Some(of)) => format!("argument {n} of {of}"),
                (None, None) => format!("argument {n}"),
            }
        }
    }
}

fn rename_names<'a>(sm: &SourceMap, at: Span, text: &'a str) -> Cow<'a, str> {
    let locals = sm.locals(at.item);
    let generated = sm.generated(at.item);
    let surface = sm.surface();
    if !surface && !sm.has_names() && locals.is_empty() {
        return Cow::Borrowed(text);
    }
    let quoted;
    let text = match surface {
        true => {
            quoted = surface_types(text);
            quoted.as_str()
        }
        false => text,
    };
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(start) = rest.find(|c: char| c.is_ascii_alphabetic() || c == '_') {
        out.push_str(&rest[..start]);
        let word = &rest[start..];
        let len = word
            .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .unwrap_or(word.len());
        let word = &word[..len];
        let local = locals
            .iter()
            .find(|(n, _)| n == word)
            .map(|(_, s)| Cow::Borrowed(s.as_str()));
        let operator = ProvedOp::from_name(word).filter(|_| surface);
        let mut after = start + len;
        // A tuple's or tuple struct's field reads as written, `t.0` and `` field `.0` ``, never
        // as its Core W name `_0`, which no surface program can write (decision 15587).
        let index = (word.strip_prefix('_'))
            .filter(|d| !d.is_empty() && d.bytes().all(|b| b.is_ascii_digit()));
        if surface && let Some(index) = index {
            let field = out.ends_with("field `");
            if field || out.ends_with('.') {
                out.push_str(if field { "." } else { "" });
                out.push_str(index);
                rest = &rest[after..];
                continue;
            }
        }
        // A tuple prints as written, `(Int, Bool)`, not as `std::tuple`'s struct.
        let tuple =
            surface && (word.strip_suffix("__std__tuple")).is_some_and(|h| h.starts_with("Tuple"));
        if tuple && let Some(args) = angle_args(&rest[after..]) {
            out.push('(');
            out.push_str(&rename_names(sm, at, args));
            out.push(')');
            rest = &rest[after + args.len() + 2..];
            continue;
        }
        // The caller an answering clause holds, which an abort of the clause would leave: no
        // value the program names, and the op's kind is why.
        const HELD: &str = "linear value `";
        if surface
            && let Some(op) = word.strip_prefix(ANSWERED)
            && let Some((_, past)) = rest[after..].split_once("` is live and unguarded")
            && out.ends_with(HELD)
        {
            out.truncate(out.len() - HELD.len());
            out.push('`');
            out.push_str(op);
            out.push_str("` is `linear`: its caller always has an answer");
            rest = past;
            continue;
        }
        // A generated local is named by what it stands for: alone in quotes, the phrase
        // replaces the quoted name; inside quoted code, its text there.
        let made = (generated.iter())
            .find_map(|g| match g {
                Generated::Local {
                    name,
                    alone,
                    inline,
                } if name == word => Some((alone.as_str(), inline.as_str())),
                _ => None,
            })
            .or_else(|| generated_kind(word).filter(|_| surface));
        if let Some((alone, inline)) = made {
            if out.ends_with('`') && rest[after..].starts_with('`') {
                out.pop();
                out.push_str(alone);
                after += 1;
            } else {
                out.push_str(inline);
            }
            rest = &rest[after..];
            continue;
        }
        match local.or_else(|| sm.surface_path(word)) {
            Some(path) => out.push_str(&sm.as_imported(at.file, &path)),
            None => out.push_str(operator.map_or(word, |op| op.operator())),
        }
        rest = &rest[after..];
    }
    out.push_str(rest);
    Cow::Owned(out)
}

/// The text between the `<` that `s` starts with and its matching `>` (an arrow's `>` aside).
fn angle_args(s: &str) -> Option<&str> {
    let body = s.strip_prefix('<')?;
    let mut depth = 0usize;
    let mut prev = ' ';
    for (i, c) in body.char_indices() {
        match c {
            '<' => depth += 1,
            '>' if prev != '-' => match depth.checked_sub(1) {
                Some(d) => depth = d,
                None => return Some(&body[..i]),
            },
            _ => {}
        }
        prev = c;
    }
    None
}

/// How a surface program's messages name a generated local no item records (`Generated`), by
/// the form of its Core W name: what it stands alone as and what it is inside quoted code.
fn generated_kind(word: &str) -> Option<(&'static str, &'static str)> {
    // `{prefix}N`: the prefix followed by at least one digit.
    let numbered = |prefix: &str| {
        (word.strip_prefix(prefix))
            .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
    };
    let temps = [
        "__b", "__bc", "__ab", "__bv", "__bp", "__bo", "__bi", "__ba", "__bx", "__cmp",
    ];
    Some(if numbered("__it") {
        ("the iterator of a `for` loop", "_")
    } else if numbered("__t") {
        ("the value of the block", "_")
    } else if numbered("__p") {
        ("the scrutinee of the `match`", "_")
    } else if numbered("__w") {
        ("the value `_` matched", "_")
    } else if numbered("__s") {
        ("`Self`", "Self")
    } else if word == "__v" {
        ("the value `?` passes on", "_")
    } else if word == "__e" {
        ("the error `?` passes on", "_")
    } else if word == "__i" {
        ("the index of the `for` loop", "_")
    } else if word == "__for" {
        ("the item of a `for` loop", "_")
    } else if numbered("__f") {
        ("the argument passed on", "_")
    } else if numbered("__arg") {
        ("the argument", "_")
    } else if numbered("__old") {
        ("the old value", "the old value")
    } else if numbered("__o") {
        ("an operand evaluated already", "_")
    } else if temps.iter().any(|p| numbered(p)) {
        ("a temporary", "_")
    } else {
        return None;
    })
}

/// `text` with each quoted Core W type, alone, after a place (`` `b: Box[_] P` ``,
/// `` `<argument 1 of f>: Rc[heap] Int` ``) or as the trait a `canon` item or bound names, written
/// as the surface writes it (`` `b: Box<P>` ``, `SurfaceTy`). A quote is a type only where it
/// parses as one whole, prints back as written and starts with a capitalised name or as a `fn`
/// type, so a quoted expression (`` `v[i]` ``, `` `div[p](…)` ``) stays as it is. Two quoted types
/// that differ but print alike differ in region: both print every region (`SurfaceTyRegions`) and
/// the message says so. A shadowed region keeps its identity (`a#2`), and the message says what it
/// names.
fn surface_types(text: &str) -> String {
    let parts: Vec<&str> = text.split('`').collect();
    // Odd parts are quoted; a quoted Core W type and what stands before and after it.
    let typed: Vec<Option<(&str, Ty, &str)>> = (parts.iter().enumerate())
        .map(|(i, q)| (i % 2 == 1).then(|| surface_quote(q)).flatten())
        .collect();
    let plain: Vec<Option<String>> = (typed.iter())
        .map(|t| t.as_ref().map(|(_, ty, _)| SurfaceTy(ty).to_string()))
        .collect();
    // A type whose surface text another, different, type's also prints.
    let alike = |i: usize| {
        let (Some((_, a, _)), Some(pa)) = (&typed[i], &plain[i]) else {
            return false;
        };
        (0..typed.len()).any(|j| match (&typed[j], &plain[j]) {
            (Some((_, b, _)), Some(pb)) => pa == pb && a != b,
            _ => false,
        })
    };
    let mut out = String::with_capacity(text.len());
    let mut shadowed: Vec<String> = Vec::new();
    let mut regions_shown = false;
    for (i, part) in parts.iter().enumerate() {
        if i > 0 {
            out.push('`');
        }
        let shown = match &typed[i] {
            Some((before, ty, after)) => {
                let ty_text = if alike(i) {
                    regions_shown = true;
                    SurfaceTyRegions(ty).to_string()
                } else {
                    plain[i].clone().unwrap_or_default()
                };
                format!("{before}{}{after}", reshadow(&ty_text))
            }
            None => part.to_string(),
        };
        if i % 2 == 1 {
            for (name, k) in shadows(&shown) {
                let id = format!("{name}#{k}");
                if !shadowed.contains(&id) {
                    shadowed.push(id);
                }
            }
        }
        out.push_str(&shown);
    }
    if regions_shown {
        out.push_str("; the two types differ only in region");
    }
    for id in shadowed {
        let name = id.split('#').next().unwrap_or_default();
        out.push_str(&format!(
            "; `{id}` is the region of an inner `{name}`, which shadows an outer `{name}`"
        ));
    }
    out
}

/// One quote's Core W type, where `surface_types` rewrites it, and what stands before it
/// (`b: `, `canon `, `T: canon(`) and after it.
fn surface_quote(q: &str) -> Option<(&str, Ty, &str)> {
    // A value with no name of its own is `<argument 1 of f>`.
    let placed = q.split_once(": ").filter(|(place, _)| {
        place.starts_with('<')
            || !place.is_empty()
                && (place.chars()).all(|c| c.is_alphanumeric() || matches!(c, '_' | '.' | '*'))
    });
    let ty_text = placed.map_or(q, |(_, t)| t);
    let (ty_text, after) = match ty_text.strip_prefix("canon(") {
        Some(t) => (t.strip_suffix(')')?, ")"),
        None => (ty_text.strip_prefix("canon ").unwrap_or(ty_text), ""),
    };
    let before = &q[..q.len() - after.len() - ty_text.len()];
    let mut head = ty_text;
    while let Some(rest) = (head.strip_prefix('&')).or_else(|| head.strip_prefix("mut ")) {
        head = rest;
    }
    let capitalised = head.chars().next().is_some_and(char::is_uppercase);
    let callback = (head.strip_prefix("fn")).is_some_and(|r| r.starts_with(['(', '[']));
    // A shadowed region's identity (`a#2`) is no syntax: parse it under a name standing for it.
    let ty_text = unshadow(ty_text);
    let ty = (parse_ty_text(&ty_text).or_else(|| untyped(&ty_text)))
        .filter(|t| (capitalised || callback) && t.to_string() == ty_text)?;
    Some((before, ty, after))
}

/// What a shadowed region `name#k` is parsed as, a name no program declares.
const SHADOW: &str = "__shadow";

/// Each `name#k` of `text` (a region of one name declared again in an inner scope) as a name
/// that parses, `name__shadowk`.
fn unshadow(text: &str) -> String {
    let mut out = text.to_string();
    for (name, k) in shadows(text) {
        out = out.replace(&format!("{name}#{k}"), &format!("{name}{SHADOW}{k}"));
    }
    out
}

/// `unshadow` undone.
fn reshadow(text: &str) -> String {
    match text.contains(SHADOW) {
        true => text.replace(SHADOW, "#"),
        false => text.to_string(),
    }
}

/// Each `name#k` in `text`, a region identity: a word, `#`, digits.
fn shadows(text: &str) -> Vec<(&str, &str)> {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let mut found = Vec::new();
    for (at, _) in text.match_indices('#') {
        let name_start = text[..at].rfind(|c: char| !word(c)).map_or(0, |s| s + 1);
        let rest = &text[at + 1..];
        let digits = rest
            .find(|c: char| !c.is_ascii_digit())
            .unwrap_or(rest.len());
        if name_start < at && digits > 0 {
            found.push((&text[name_start..at], &rest[..digits]));
        }
    }
    found
}

/// The type `text` prints, of those Core W has no syntax for: a queue or slot table whose
/// element type nothing has fixed yet.
fn untyped(text: &str) -> Option<Ty> {
    [Ty::NewQueue, Ty::NewSlots]
        .into_iter()
        .find(|t| t.to_string() == text)
}
