//! `carry-local` and `carry-param`: what a local or a parameter names goes into a carrier (a struct,
//! a tuple, an array, a `Buf`, an `Option`, a `Box`, an `Rc`, a `Mutex`, what a generic function
//! answers, or what a callback, a lock or a clause lends to the code after it), by value or by `&mut`,
//! and every use of it reads it there. `carry-code`: a statement, or the rest of a block, is run by
//! other code (`RUNNERS`): a closure, a callback, a lock, a clause, a `drop`, a task or a callee that is
//! handed what it uses. `carry-over`: a method that a trait provides is called in the place of a
//! statement, or before it, and an impl's own, at a type that holds nothing, a borrow, an `Atomic`, a
//! `Mutex` or an owner, does the statement, or keeps what it is handed. A rule told of a local is often not told of the same storage behind an element
//! or a field, nor one told of a write here of the same write there.
//!
//! They edit a program's tokens, on the surface and in Core W alike, reading names, brackets and the
//! types that a `let` or a parameter shows; `selfhost/fuzz/carry.weir` has the same four, by the same
//! names, for the self-hosted checker.
//! Core W writes a generic's type arguments out, so there a carrier is an array, which needs none, or a
//! struct where the program says the type.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use crate::common::Rng;

/// A token, and whether nothing stands between it and the one before: `->` is two.
#[derive(Clone)]
struct Tok {
    text: String,
    glued: bool,
}

/// A program's tokens, and of each bracket the other one's place (its own of any other token).
struct Toks {
    all: Vec<Tok>,
    mate: Vec<usize>,
    surface: bool,
}

/// What each function's row is to have, by its name, its parameters' bracket and its body's.
type Rows = BTreeMap<(usize, usize, usize), BTreeSet<&'static str>>;

/// What an edit puts in the place of tokens `at`.
struct Put {
    at: Range<usize>,
    text: String,
}

fn put(at: Range<usize>, text: impl Into<String>) -> Put {
    let text = text.into();
    Put { at, text }
}

/// Whether one character and a `'` begin `s`.
fn quote_after(s: &str) -> bool {
    let mut cs = s.chars();
    cs.next().is_some() && cs.next() == Some('\'')
}

fn cut(src: &str) -> Vec<Tok> {
    let b = src.as_bytes();
    let is_word = |c: u8| c == b'_' || c.is_ascii_alphanumeric() || c >= 0x80;
    let quoted = |mut i: usize, q: u8| {
        while i < b.len() && b[i] != q {
            i += if b[i] == b'\\' { 2 } else { 1 };
        }
        (i + 1).min(b.len())
    };
    let (mut out, mut i, mut glued) = (Vec::new(), 0, false);
    while i < b.len() {
        if b[i].is_ascii_whitespace() {
            (i, glued) = (i + 1, false);
            continue;
        }
        if b[i..].starts_with(b"//") {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
            glued = false;
            continue;
        }
        let end = match b[i] {
            b'"' => quoted(i + 1, b'"'),
            // A character; a label is a mark and a word.
            b'\'' if b.get(i + 1) == Some(&b'\\') => quoted(i + 3, b'\''),
            b'\'' if quote_after(&src[i + 1..]) => quoted(i + 1, b'\''),
            c if is_word(c) => i + b[i..].iter().take_while(|&&c| is_word(c)).count(),
            _ => i + 1,
        };
        out.push(Tok {
            text: src[i..end].to_string(),
            glued,
        });
        (i, glued) = (end, true);
    }
    out
}

impl Toks {
    /// `None`: its brackets do not match.
    fn of(src: &str, surface: bool) -> Option<Toks> {
        let all = cut(src);
        let mut mate: Vec<usize> = (0..all.len()).collect();
        let mut open = Vec::new();
        for (i, t) in all.iter().enumerate() {
            match t.text.as_str() {
                "(" | "[" | "{" => open.push(i),
                ")" | "]" | "}" => {
                    let o = open.pop()?;
                    (mate[o], mate[i]) = (i, o);
                }
                _ => {}
            }
        }
        open.is_empty().then_some(Toks { all, mate, surface })
    }

    fn at(&self, i: usize) -> &str {
        self.all.get(i).map_or("", |t| t.text.as_str())
    }

    fn is(&self, i: usize, s: &str) -> bool {
        self.at(i) == s
    }

    fn before(&self, i: usize) -> &str {
        i.checked_sub(1).map_or("", |i| self.at(i))
    }

    /// Whether tokens `i` and `i + 1` are the two bytes of `s`, together.
    fn pair(&self, i: usize, s: &str) -> bool {
        let (a, b) = s.split_at(1);
        self.is(i, a) && self.is(i + 1, b) && self.all[i + 1].glued
    }

    /// Whether token `i` is a name a value may have.
    fn is_name(&self, i: usize) -> bool {
        let w = self.at(i);
        w.starts_with(|c: char| c.is_ascii_lowercase() || c == '_') && !KEYWORDS.contains(&w)
    }

    fn opens(&self, i: usize) -> bool {
        matches!(self.at(i), "(" | "[" | "{")
    }

    fn shuts(&self, i: usize) -> bool {
        matches!(self.at(i), ")" | "]" | "}")
    }

    fn text(&self, at: Range<usize>) -> String {
        let mut out = String::new();
        for t in &self.all[at] {
            if !t.glued && !out.is_empty() {
                out.push(' ');
            }
            out.push_str(&t.text);
        }
        out
    }

    /// The program with `puts` in place, of two at one place the first first; `None` where two overlap.
    fn with(&self, mut puts: Vec<Put>) -> Option<String> {
        puts.sort_by_key(|p| (p.at.start, p.at.end));
        let (mut out, mut from) = (String::new(), 0);
        for p in &puts {
            if p.at.start < from {
                return None;
            }
            out.push_str(&self.text(from..p.at.start));
            out.push(' ');
            out.push_str(&p.text);
            out.push(' ');
            from = p.at.end;
        }
        out.push_str(&self.text(from..self.all.len()));
        out.push('\n');
        Some(out)
    }

    /// Past the first of `ends` from `i` on that no bracket holds; `None`: a bracket closes first.
    fn find(&self, mut i: usize, ends: &[&str]) -> Option<usize> {
        while i < self.all.len() && !self.shuts(i) {
            if ends.contains(&self.at(i)) {
                return Some(i);
            }
            i = self.mate[i] + 1;
        }
        None
    }

    /// The bracket around token `i`.
    fn around(&self, i: usize) -> Option<usize> {
        let mut j = i;
        while j > 0 {
            j -= 1;
            if self.opens(j) {
                return Some(j);
            }
            j = self.mate[j];
        }
        None
    }

    /// The statement token `i` is in, without its `;`, and whether one ends it.
    fn stmt(&self, i: usize) -> Option<(Range<usize>, bool)> {
        let mut i = i;
        loop {
            let o = self.around(i)?;
            let (mut lo, mut part) = (i, false);
            while lo > o + 1 {
                if self.is(lo - 1, ";") {
                    break;
                }
                // The arms of a `match`, the fields of a literal, or what follows a comma.
                part |= self.is(lo - 1, ",") || self.pair(lo - 2, "=>");
                lo = self.mate[lo - 1];
            }
            let field = !self.pair(lo + 1, "::") && self.is(lo + 1, ":");
            if !self.is(o, "{") || part || field {
                i = o;
                continue;
            }
            let end = self.find(i, &[";"]);
            // The arm of a `match` that has one.
            if self.find(i, &["="]).is_some_and(|e| self.pair(e, "=>")) {
                i = o;
                continue;
            }
            return Some((lo..end.unwrap_or(self.mate[o]), end.is_some()));
        }
    }

    /// Where `lo..hi` uses the word that token `w` is.
    fn uses(&self, w: usize, at: Range<usize>) -> Vec<usize> {
        at.filter(|&k| {
            self.is(k, self.at(w))
                && !matches!(self.before(k), "let" | "fn")
                && (!self.is(k.wrapping_sub(1), ".") || self.pair(k.wrapping_sub(2), ".."))
                && (!self.is(k + 1, ":") || self.pair(k + 1, "::"))
        })
        .collect()
    }

    /// Whether `destroy` or the like ends what token `k` names.
    fn is_ended(&self, k: usize) -> bool {
        matches!(self.before(k), "destroy" | "discard" | "forget") && !self.is(k + 1, ".")
    }

    /// Whether the place that begins at `k` is written there, or lent by `&mut`.
    fn writes(&self, k: usize) -> bool {
        let mut j = k + 1;
        while self.is(j, ".") && self.is_name(j + 1) {
            j += 2;
        }
        self.before(k) == "mut" || self.is(j, "=") && !self.is(j + 1, "=") && !self.is(j + 1, ">")
    }

    /// Whether a field or a method of what token `k` names is asked for.
    fn asks_field(&self, k: usize) -> bool {
        self.is(k + 1, ".") && !self.pair(k + 1, "..")
    }

    /// The type that a function whose body ends at token `end` answers; `None`: what ends there is
    /// no function's body, or it answers nothing.
    fn answer(&self, end: usize) -> Option<String> {
        let (_, params, body) = (self.fns().into_iter()).find(|f| self.mate[f.2] == end)?;
        let k = self.mate[params] + 1;
        let of_head = |&j: &usize| matches!(self.at(j), "with" | "requires" | "ensures");
        let to = (k..body).find(of_head).unwrap_or(body);
        self.pair(k, "->").then(|| self.text(k + 2..to))
    }

    /// The commas' parts of what bracket `o` holds.
    fn parts(&self, o: usize) -> Vec<Range<usize>> {
        let (mut out, mut lo, mut i, mut angles) = (Vec::new(), o + 1, o + 1, 0);
        while i < self.mate[o] {
            match self.at(i) {
                "<" => angles += 1,
                ">" if angles > 0 && !self.pair(i - 1, "->") => angles -= 1,
                "," if angles == 0 => {
                    out.push(lo..i);
                    lo = i + 1;
                }
                _ => {}
            }
            i = self.mate[i] + 1;
        }
        if lo < i {
            out.push(lo..i);
        }
        out
    }

    /// The functions: each one's name, the bracket of its parameters and its body's.
    fn fns(&self) -> Vec<(usize, usize, usize)> {
        (1..self.all.len())
            .filter(|&n| self.is(n - 1, "fn") && (self.is_name(n) || self.is(n, "main")))
            .filter_map(|n| {
                let open = self.past_types(n + 1);
                let caps = if self.is(open, "[") {
                    self.mate[open] + 1
                } else {
                    open
                };
                let mut b = self.is(caps, "(").then(|| self.mate[caps] + 1)?;
                // `&{a} T` and `drops {a}` are of the head.
                loop {
                    b = self.find(b, &["{", ";"])?;
                    if self.is(b, ";") {
                        return None;
                    }
                    if !matches!(self.before(b), "&" | "drops" | "mut") {
                        return Some((n, caps, b));
                    }
                    b = self.mate[b] + 1;
                }
            })
            .collect()
    }

    /// Past the `<…>` at `i`, if one is there.
    fn past_types(&self, from: usize) -> usize {
        if !self.is(from, "<") {
            return from;
        }
        let (mut i, mut deep) = (from, 0);
        while i < self.all.len() {
            // A comparison.
            if self.shuts(i) || self.is(i, ";") {
                return from;
            }
            match self.at(i) {
                "<" => deep += 1,
                ">" if !self.pair(i - 1, "->") => deep -= 1,
                _ => {}
            }
            i = self.mate[i] + 1;
            if deep == 0 {
                break;
            }
        }
        i
    }

    /// The function around token `i`, of `fns`.
    fn fn_of(&self, fns: &[(usize, usize, usize)], i: usize) -> Option<usize> {
        (fns.iter()).rposition(|&(n, _, b)| n < i && i < self.mate[b])
    }

    /// Notes that the function around token `i` needs `caps`, and each that calls one that does.
    fn needs(&self, i: usize, caps: &[&'static str], rows: &mut Rows) {
        let fns = self.fns();
        let Some(first) = self.fn_of(&fns, i) else {
            return;
        };
        let (mut work, mut seen) = (vec![first], BTreeSet::from([first]));
        while let Some(f) = work.pop() {
            rows.entry(fns[f]).or_default().extend(caps);
            for (g, &(_, _, b)) in fns.iter().enumerate() {
                if !self.uses_called(fns[f].0, b..self.mate[b]).is_empty() && seen.insert(g) {
                    work.push(g);
                }
            }
        }
    }

    /// Has each function of `rows` say what it lacks.
    fn declare(&self, rows: Rows, puts: &mut Vec<Put>) {
        for ((name, params, body), caps) in rows {
            // A clause has the row of its handler.
            if self.in_handler(name) {
                continue;
            }
            let row = (self.mate[params]..body).find(|&k| self.is(k, "with"));
            let has = |c: &str| row.is_some_and(|r| (r..body).any(|k| self.is(k, c)));
            let more: Vec<&str> = caps.into_iter().filter(|c| !has(c)).collect();
            if more.is_empty() {
                continue;
            }
            let more = more.join(", ");
            puts.push(match row {
                Some(r) => put(r + 1..r + 1, format!("{more},")),
                None => {
                    // Before what it requires and ensures.
                    let at = (self.mate[params]..body)
                        .find(|&k| matches!(self.at(k), "requires" | "ensures"))
                        .unwrap_or(body);
                    put(at..at, format!("with {more}"))
                }
            });
        }
    }

    fn in_handler(&self, i: usize) -> bool {
        let Some(mut j) = self.around(i) else {
            return false;
        };
        while j > 0 && !matches!(self.before(j), ";" | "}") {
            j = self.mate[j - 1];
            if self.is(j, "handler") {
                return true;
            }
        }
        false
    }

    /// Whether token `i` is in a function of std's, which an elaborated program has among its own.
    fn in_std(&self, fns: &[(usize, usize, usize)], i: usize) -> bool {
        (self.fn_of(fns, i)).is_some_and(|f| self.at(fns[f].0).contains("__std__"))
    }

    /// The `(` of each call, in `at`, of the function or method that token `n` names.
    fn uses_called(&self, n: usize, at: Range<usize>) -> Vec<usize> {
        at.filter(|&k| self.is(k, self.at(n)) && !self.is(k.wrapping_sub(1), "fn"))
            .filter_map(|k| {
                let mut o = self.past_types(k + 1);
                if self.is(o, "[") {
                    o = self.mate[o] + 1;
                }
                self.is(o, "(").then_some(o)
            })
            .collect()
    }

    fn fresh(&self, base: &str) -> String {
        (1..)
            .map(|n| format!("{base}{n}"))
            .find(|w| !self.all.iter().any(|t| t.text == *w))
            .expect("a number is free")
    }

    fn has(&self, w: &str) -> bool {
        self.all.iter().any(|t| t.text == w)
    }
}

const KEYWORDS: &[&str] = &[
    "self", "let", "if", "else", "match", "loop", "while", "for", "in", "break", "continue",
    "return", "fn", "with", "mut", "true", "false", "resume", "destroy", "forget", "discard",
    "unsafe", "main", "move", "_",
];

#[derive(Clone, Copy, PartialEq, Eq)]
enum Carrier {
    Struct,
    Tuple,
    Array,
    Buf,
    Opt,
    Boxed,
    Rc,
    Mutex,
    /// As it is, but answered by a generic function.
    Answered,
    /// Lent by `&mut` to the rest of the block: by a callback's caller, `F: Fn` or `fn`, by a lock,
    /// and by a clause.
    Called,
    Plain,
    Locked,
    Claused,
}

use Carrier::*;

const CARRIERS: [Carrier; 13] = [
    Struct, Tuple, Array, Buf, Opt, Boxed, Rc, Mutex, Answered, Called, Plain, Locked, Claused,
];

impl Carrier {
    fn name(self) -> &'static str {
        match self {
            Struct => "struct",
            Tuple => "tuple",
            Array => "array",
            Buf => "buf",
            Opt => "option",
            Boxed => "box",
            Rc => "rc",
            Mutex => "mutex",
            Answered => "answer",
            Called => "callback",
            Plain => "fn-callback",
            Locked => "lock",
            Claused => "clause",
        }
    }

    fn lends(self) -> bool {
        matches!(self, Called | Plain | Locked | Claused)
    }

    /// It with `v` in it.
    fn of(self, v: &str) -> String {
        match self {
            Struct => format!("Cy {{ t: {v} }}"),
            Tuple => format!("(1, {v})"),
            Array => format!("[{v}]"),
            Buf => format!("cy_buf({v})"),
            Opt => format!("Some({v})"),
            Boxed => format!("Box::new({v})"),
            Rc => format!("rc({v})"),
            Mutex => format!("mutex({v})"),
            Answered => format!("cy_id({v})"),
            // Up to the code that it is lent to.
            Called => format!("cy_own({v}, "),
            Plain => format!("cy_lend({v}, "),
            Locked => format!("mutex({v}).with_lock("),
            Claused => format!("with CyLender({v}, "),
        }
    }

    fn ty(self, t: &str) -> String {
        match self {
            Struct => format!("Cy<{t}>"),
            Tuple => format!("(Int, {t})"),
            Array => format!("[{t}; 1]"),
            Buf => format!("Buf<{t}>"),
            Opt => format!("Option<{t}>"),
            Boxed => format!("Box<{t}>"),
            Rc => format!("Rc<{t}>"),
            Mutex => format!("Mutex<{t}>"),
            Answered | Called | Plain | Locked | Claused => t.to_string(),
        }
    }

    /// What it holds, `c` being it or, where `by_mut`, a borrow of it; to be written where `writes`.
    /// `held`: what the `&mut` in it points to, of which a field is asked for where `field`.
    fn inside(self, c: &str, by_mut: bool, writes: bool, held: bool, field: bool) -> String {
        // An element that is no `copy` is no value: it is read through a borrow.
        if held && matches!(self, Array | Buf) {
            return match (field, writes) {
                (true, _) => format!("{c}[0]"),
                (_, true) => format!("(**&mut {c}[0])"),
                (_, false) => format!("(**&{c}[0])"),
            };
        }
        let place = self.place(c, by_mut, writes);
        if held { format!("(*{place})") } else { place }
    }

    fn place(self, c: &str, by_mut: bool, writes: bool) -> String {
        match self {
            Struct => format!("{c}.t"),
            Tuple => format!("{c}.1"),
            Array | Buf => format!("{c}[0]"),
            Opt if writes => format!("(*{c}.as_mut().expect(\"c\"))"),
            Opt => format!("(*{c}.as_ref().expect(\"c\"))"),
            Boxed | Rc if by_mut => format!("(**{c})"),
            Boxed | Rc => format!("(*{c})"),
            // The parameter of the callback that its lock hands it to.
            Mutex => format!("(*{c})"),
            Answered if by_mut => format!("(*{c})"),
            Answered => c.to_string(),
            Called | Plain | Locked | Claused => format!("(*{c})"),
        }
    }

    /// The capabilities that making it and reaching into it take.
    fn caps(self, slice: bool) -> &'static [&'static str] {
        match self {
            Struct | Tuple | Answered | Called | Plain | Claused => &[],
            Array if slice => &["Panic"],
            Array => &[],
            Buf => &["Alloc", "Panic"],
            Opt => &["Panic"],
            Boxed | Rc => &["Alloc"],
            Mutex | Locked => &["Lock"],
        }
    }
}

/// What the carriers use: the name of each and the item.
const ITEMS: [(&str, &str); 6] = [
    ("Cy", "struct Cy<T> { t: T }"),
    ("cy_id", "fn cy_id<T>(x: T) -> T { x }"),
    (
        "cy_run",
        "fn cy_run<R, F: Fn() -> R>(f: F) -> R with F::E { f() }",
    ),
    (
        "cy_own",
        "fn cy_own<T, R: owned, F: Fn(&mut T) -> R>(x: T, f: F) -> R with F::E { f(&mut x) }",
    ),
    (
        "cy_lend",
        "fn cy_lend<T, R: owned>(x: T, f: fn(&mut T) -> R) -> R { f(&mut x) }",
    ),
    (
        "CyLender",
        "effect CyLent { fn cy_lent(); } handler CyLender<T>(mut x: T, f: fn(&mut T)) for CyLent { fn cy_lent() { let f = self.f; f(&mut self.x) } }",
    ),
];

/// The items that `text`, made of `t`, needs and `t` lacks.
fn items(t: &Toks, text: &str) -> String {
    let made = cut(text);
    let wants = |w: &str| !t.has(w) && made.iter().any(|m| m.text == w);
    let mut out = String::new();
    for (name, item) in ITEMS {
        if wants(name) {
            out.push_str(item);
            out.push('\n');
        }
    }
    let imports = |k: usize, w: &str| t.is(k, "use") && t.uses_word(k, w);
    let mut import = |w: &str, of: &str| {
        if !(0..t.all.len()).any(|k| imports(k, w)) {
            out.push_str(&format!("use std::{of}::{{{w}}};\n"));
        }
    };
    if wants("cy_buf") {
        import("Buf", "buf");
    }
    for w in ["Fork", "Pool", "Scope", "Tasks"] {
        if wants(w) {
            import(w, "task");
        }
    }
    if wants("cy_buf") {
        out.push_str(
            "fn cy_buf<T>(x: T) -> Buf<T> with Alloc { let b: Buf<T> = Buf::new(); b.push(x); b }\n",
        );
    }
    out
}

impl Toks {
    fn uses_word(&self, k: usize, w: &str) -> bool {
        (k..self.all.len())
            .take_while(|&j| !self.is(j, ";"))
            .any(|j| self.is(j, w))
    }
}

/// `let p = e;` → `let p = C(e);`, or `let q = e; let p = C(&mut q);`, that itself, by `&mut`, as a
/// slice, or by `&mut` in a struct. How: `mut` where it holds a borrow, the carrier, and what `p` is.
pub fn local(src: &str, surface: bool, rng: &mut Rng) -> Option<(String, String)> {
    let t = Toks::of(src, surface)?;
    let mut sites = Vec::new();
    let fns = t.fns();
    for l in 0..t.all.len() {
        if !t.is(l, "let") || !t.is_name(l + 1) || !(t.is(l + 2, "=") || t.is(l + 2, ":")) {
            continue;
        }
        let (Some(eq), Some(end)) = (t.find(l, &["="]), t.find(l, &[";"])) else {
            continue;
        };
        let Some(o) = t.around(l) else { continue };
        // To where the block ends, or the name is given anew.
        let again = |&k: &usize| t.is(k, "let") && t.is(k + 1, t.at(l + 1));
        let to = (end..t.mate[o]).find(again).unwrap_or(t.mate[o]);
        let uses = t.uses(l + 1, end..to);
        // A closure is called by its name.
        let called = uses.iter().any(|&k| t.is(k + 1, "("));
        if eq < end && !uses.is_empty() && !called && !t.in_std(&fns, l) {
            sites.push((l, eq, end, uses));
        }
    }
    let (l, eq, end, uses) = rng.pick(&sites)?.clone();
    let p = t.at(l + 1).to_string();
    // What a guard after it ends stays with the value.
    let e = t.text(eq + 1..end);
    let ty = t.is(l + 2, ":").then(|| t.text(l + 3..eq));
    let held = rng.chance(40);
    if !surface {
        return core_local(&t, l, eq, end, &uses, held, rng);
    }
    let c = *rng.pick(&CARRIERS)?;
    if c.lends() {
        return lent(&t, (l, eq, end), &uses, (c, held));
    }
    // As what `p` stands for it.
    let of = match c {
        // What is answered as it is has no storage of its own to be borrowed.
        Mutex | Answered => 0,
        Array | Buf => rng.below(6),
        _ => rng.below(4),
    };
    let (slice, by_mut, in_struct) = (of >= 4, of >= 2, of == 3 || of == 5);
    let (q, r) = (t.fresh("cyq"), t.fresh("cyr"));
    let mut head = String::new();
    let mut put_in = |name: &str, ty: Option<String>, v: &str| {
        let ty = ty.map_or(String::new(), |t| format!(": {t}"));
        head.push_str(&format!("let {name}{ty} = {v}; "));
    };
    let (v, vty) = if held {
        put_in(&q, ty.clone(), &e);
        (format!("&mut {q}"), ty.map(|t| format!("&mut {t}")))
    } else {
        (e, ty)
    };
    let by_id = c != Answered && rng.chance(20);
    let v = if by_id { Answered.of(&v) } else { v };
    let cty = vty.map(|t| c.ty(&t));
    if by_mut {
        put_in(&r, cty, &c.of(&v));
        let borrow = format!("&mut {r}{}", if slice { "[..]" } else { "" });
        let v = if in_struct {
            Struct.of(&borrow)
        } else {
            borrow
        };
        put_in(&p, None, &v);
    } else {
        put_in(&p, cty, &c.of(&v));
    }
    let base = if in_struct {
        format!("{p}.t")
    } else {
        p.clone()
    };
    let mut puts = vec![put(l..end + 1, head)];
    let mut caps = c.caps(slice);
    let mut left = uses;
    let all = matches!(c, Array | Buf) && rng.chance(30);
    let mut looped = false;
    while let Some(&k) = left.first() {
        let (s, ended) = t.stmt(k)?;
        let mine: Vec<usize> = left.iter().copied().filter(|k| s.contains(k)).collect();
        left.retain(|k| !s.contains(k));
        let is_let = t.is(s.start, "let");
        let each = all && !is_let && ended;
        // What the statement's own `let`, lock or loop names, or `None`: the place itself.
        let given = if c == Mutex {
            // The statement under its lock, or what a `let` binds.
            let cy = t.fresh("cyt");
            let from = if is_let {
                t.find(s.start, &["="])? + 1
            } else {
                s.start
            };
            let (open, shut) = match (is_let, ended) {
                (true, _) => ("", ")"),
                (false, true) => ("{", "; })"),
                (false, false) => ("{", "})"),
            };
            puts.push(put(from..from, format!("{p}.with_lock(|{cy}| {open}")));
            puts.push(put(s.end..s.end, shut));
            Some(cy)
        } else if each {
            let cy = t.fresh("cye");
            let star = if by_mut { "*" } else { "" };
            puts.push(put(
                s.start..s.start,
                format!("for {cy} in &mut {star}{base} {{"),
            ));
            puts.push(put(s.end..s.end, "; }"));
            looped = true;
            Some(cy)
        } else {
            None
        };
        for k in mine {
            if t.is_ended(k) {
                // What held the value goes, and it with it.
                if by_mut {
                    puts.push(put(k..k + 1, r.clone()));
                }
                continue;
            }
            let field = t.is(k + 1, ".") && !t.pair(k + 1, "..");
            let name = match &given {
                Some(cy) if held => format!("(**{cy})"),
                Some(cy) => format!("(*{cy})"),
                None => {
                    let writes = t.writes(k) || rng.chance(if field { 50 } else { 20 });
                    c.inside(&base, by_mut, writes, held, field)
                }
            };
            puts.push(put(k..k + 1, name));
        }
    }
    if c == Array && looped && !slice {
        caps = &[];
    }
    let mut rows = Rows::new();
    t.needs(l, caps, &mut rows);
    t.declare(rows, &mut puts);
    let how = format!(
        "{}{}{}{}",
        if held { "mut-" } else { "" },
        c.name(),
        [
            "",
            "",
            "-by-mut",
            "-in-struct",
            "-slice",
            "-slice-in-struct"
        ][of],
        if looped { "-each" } else { "" }
    ) + if by_id { "-of-answer" } else { "" };
    let text = t.with(puts)?;
    let more = items(&t, &text);
    Some((finished(text, &more), how))
}

/// `let p = e; …` → `c(e, |p| { … })`, the rest of the block being lent what `p` names.
fn lent(
    t: &Toks,
    (l, eq, end): (usize, usize, usize),
    uses: &[usize],
    (c, held): (Carrier, bool),
) -> Option<(String, String)> {
    let p = t.at(l + 1);
    let mut head = String::new();
    let mut v = t.text(eq + 1..end);
    if held {
        let q = t.fresh("cyq");
        let ty = if t.is(l + 2, ":") {
            format!(": {}", t.text(l + 3..eq))
        } else {
            String::new()
        };
        head = format!("let {q}{ty} = {v}; ");
        v = format!("&mut {q}");
    }
    let shut = t.mate[t.around(l)?];
    // A clause answers nothing: what the block does is put in a local.
    let out = c == Claused && t.answer(shut).is_some();
    let (first, set, last) = match (out, c) {
        (true, _) => (
            "let cyo = None; ",
            "cyo = Some({ ",
            "}) }) { cy_lent() }; cyo.expect(\"c\")",
        ),
        (_, Claused) => ("", "", "}) { cy_lent() }"),
        _ => ("", "", "})"),
    };
    let mut puts = vec![
        put(
            l..end + 1,
            format!("{head}{first}{}|{p}| {{ {set}", c.of(&v)),
        ),
        put(shut..shut, last),
    ];
    for &k in uses {
        if t.is_ended(k) {
            return None;
        }
        if !t.asks_field(k) {
            let stars = if held { "**" } else { "*" };
            puts.push(put(k..k + 1, format!("({stars}{p})")));
        }
    }
    let mut rows = Rows::new();
    t.needs(l, c.caps(false), &mut rows);
    if out {
        t.needs(l, &["Panic"], &mut rows);
    }
    t.declare(rows, &mut puts);
    let text = t.with(puts)?;
    let more = items(t, &text);
    Some((finished(text, &more), how(c.name(), held)))
}

/// `text` with the items `more`, its imports first.
fn finished(text: String, more: &str) -> String {
    let (uses, rest): (Vec<&str>, Vec<&str>) = more.lines().partition(|l| l.starts_with("use "));
    format!("{}\n{text}{}\n", uses.join("\n"), rest.join("\n"))
}

/// The same of Core W: an array, whose element a `let` before each statement borrows, or a struct
/// where the program says the type.
fn core_local(
    t: &Toks,
    l: usize,
    eq: usize,
    end: usize,
    uses: &[usize],
    held: bool,
    rng: &mut Rng,
) -> Option<(String, String)> {
    let p = t.at(l + 1);
    let e = t.text(eq + 1..end);
    let ty = t.is(l + 2, ":").then(|| t.text(l + 3..eq));
    let q = t.fresh("cyq");
    let mut puts = Vec::new();
    let first = if held {
        let ty = ty.as_ref().map_or(String::new(), |t| format!(": {t}"));
        format!("let {q}{ty} = {e}; ")
    } else {
        String::new()
    };
    let v = if held { format!("&mut {q}") } else { e };
    if let Some(ty) = ty.as_ref().filter(|_| rng.chance(50)) {
        let ty = if held {
            format!("&mut {ty}")
        } else {
            ty.clone()
        };
        puts.push(put(
            l..end + 1,
            format!("{first}let {p} = Cy<{ty}> {{ t: {v} }};"),
        ));
        let name = if held {
            format!("(*{p}.t)")
        } else {
            format!("{p}.t")
        };
        let read = uses.iter().filter(|&&k| !t.is_ended(k));
        puts.extend(read.map(|&k| put(k..k + 1, name.clone())));
        let text = t.with(puts)?;
        let more = core_struct(t, &ty);
        return Some((text + &more, how("struct", held)));
    }
    puts.push(put(l..end + 1, format!("{first}let {p} = [{v}];")));
    let mut left = uses.to_vec();
    let mut n = 0;
    while let Some(&k) = left.first() {
        let (s, _) = t.stmt(k)?;
        n += 1;
        let cy = format!("{}_{n}", t.fresh("cye"));
        let mine: Vec<usize> = left.iter().copied().filter(|k| s.contains(k)).collect();
        let borrow = if mine.iter().any(|&k| t.writes(k)) || rng.chance(30) {
            "array_mut(&mut"
        } else {
            "array_ref(&"
        };
        puts.push(put(
            s.start..s.start,
            format!("let {cy} = {borrow} {p}, 0usize);"),
        ));
        let name = if held {
            format!("(**{cy})")
        } else {
            format!("(*{cy})")
        };
        let read = mine.iter().filter(|&&k| !t.is_ended(k));
        puts.extend(read.map(|&k| put(k..k + 1, name.clone())));
        left.retain(|k| !s.contains(k));
    }
    Some((t.with(puts)?, how("array", held)))
}

fn how(c: &str, held: bool) -> String {
    format!("{}{c}", if held { "mut-" } else { "" })
}

/// The struct of Core W that holds a `ty`, of the kind such a value most likely has.
fn core_struct(t: &Toks, ty: &str) -> String {
    let plain = ["&", "Int", "Bool", "usize", "Ref"]
        .iter()
        .any(|w| ty.starts_with(w));
    let kind = if plain { "forget" } else { "destruct" };
    if t.has("Cy") {
        return String::new();
    }
    format!("struct Cy<T: {kind}>: {kind} {{ t: T }}\n")
}

/// `fn f(p: T)` → `fn f(p: C<T>)`, `&C<T>` or `&mut C<T>`, and each call hands it one. How: the
/// carrier, and what the parameter is; `mut` where a `p: &T` is held there by `&mut`.
pub fn param(src: &str, surface: bool, rng: &mut Rng) -> Option<(String, String)> {
    let t = Toks::of(src, surface)?;
    let mut sites = Vec::new();
    for (n, params, body) in t.fns() {
        if t.at(n).contains("__std__") {
            continue;
        }
        let ps = t.parts(params);
        let calls = t.uses_called(n, 0..t.all.len());
        let method = ps
            .iter()
            .any(|p| (p.clone()).take(4).any(|k| t.is(k, "self")));
        if calls.is_empty() {
            continue;
        }
        for (i, p) in ps.iter().enumerate() {
            // In Core W a caller would have to say what stands for a parameter of `f<…>`.
            let given = |j: usize| {
                let w = t.at(j);
                w.starts_with(char::is_alphabetic) && (n + 1..params).any(|k| t.is(k, w))
            };
            let generic = !surface && p.clone().skip(2).any(given);
            // A callback is called by its name.
            let called = || (t.uses(p.start, body..t.mate[body]).iter()).any(|&k| t.is(k + 1, "("));
            if t.is_name(p.start) && t.is(p.start + 1, ":") && !generic && !called() {
                sites.push((
                    params,
                    body,
                    i - usize::from(method && i > 0),
                    p.clone(),
                    calls.clone(),
                ));
            }
        }
    }
    let (params, body, i, p, calls) = rng.pick(&sites)?.clone();
    let c = if surface {
        *rng.pick(&[Struct, Struct, Tuple, Array, Opt, Boxed, Buf, Answered])?
    } else {
        Struct
    };
    let (by, borrow) = *rng.pick(&[("", ""), ("-by-ref", "&"), ("-by-mut", "&mut ")])?;
    let slice = !borrow.is_empty() && matches!(c, Array | Buf) && rng.chance(50);
    let by_id = surface && c != Answered && rng.chance(20);
    let name = t.at(p.start).to_string();
    // What is lent by `&` may be held by `&mut` instead: the callee has a shared view of the holder.
    let lent = |r: &Range<usize>| t.is(r.start, "&") && !t.is(r.start + 1, "mut");
    let args: Vec<Range<usize>> = calls
        .iter()
        .map(|&o| t.parts(o).get(i).cloned())
        .collect::<Option<_>>()?;
    let ty_at = p.start + 2..p.end;
    let held =
        lent(&ty_at) && args.iter().all(lent) && !t.is(ty_at.start + 1, "{") && rng.chance(50);
    let ty = if held {
        format!("&mut {}", t.text(ty_at.start + 1..ty_at.end))
    } else {
        t.text(ty_at.clone())
    };
    let cty = match (slice, c) {
        (true, _) => format!("[{ty}]"),
        (false, c) => c.ty(&ty),
    };
    let mut puts = vec![put(ty_at, format!("{borrow}{cty}"))];
    let mut rows = Rows::new();
    // What it is for in `requires` too.
    for k in t.uses(p.start, t.mate[params]..t.mate[body]) {
        if t.is_ended(k) {
            continue;
        }
        let field = t.is(k + 1, ".");
        let writes = borrow != "&" && (t.writes(k) || rng.chance(if field { 50 } else { 20 }));
        let inside = if held {
            let it = c.inside(&name, !borrow.is_empty(), false, true, field);
            if field { it } else { format!("(&{it})") }
        } else {
            c.place(&name, !borrow.is_empty(), writes)
        };
        puts.push(put(k..k + 1, inside));
    }
    for (n, (&o, a)) in calls.iter().zip(args).enumerate() {
        // The `&` of what is held is written anew.
        let a = a.start + usize::from(held)..a.end;
        let by = if held { "&mut " } else { "" };
        if held {
            puts.push(put(a.start - 1..a.start, ""));
        }
        let (open, shut) = if surface {
            let v = c.of("\u{1}");
            let v = if by_id { Answered.of(&v) } else { v };
            let (a, b) = v.split_once('\u{1}').expect("one is there");
            (
                format!("{borrow}{a}{by}"),
                format!("{b}{}", if slice { "[..]" } else { "" }),
            )
        } else {
            // Only a place is lent: the statement binds it first.
            let made = format!("Cy<{ty}> {{ t: {by}{} }}", t.text(a.clone()));
            let made = if borrow.is_empty() {
                made
            } else {
                let cy = format!("{}_{n}", t.fresh("cyp"));
                let (s, _) = t.stmt(o)?;
                puts.push(put(s.start..s.start, format!("let {cy} = {made};")));
                format!("{borrow}{cy}")
            };
            puts.push(put(a, made));
            continue;
        };
        puts.push(put(a.start..a.start, open));
        puts.push(put(a.end..a.end, shut));
        if surface && c.caps(slice).contains(&"Alloc") {
            t.needs(o, &["Alloc"], &mut rows);
        }
    }
    if surface && c.caps(slice).contains(&"Panic") {
        t.needs(body + 1, &["Panic"], &mut rows);
    }
    t.declare(rows, &mut puts);
    let text = t.with(puts)?;
    let how = format!(
        "{}{}{by}{}",
        if held { "mut-" } else { "" },
        c.name(),
        if slice { "-slice" } else { "" }
    ) + if by_id { "-of-answer" } else { "" };
    if !surface {
        let more = core_struct(&t, &ty);
        return Some((text + &more, how));
    }
    let more = items(&t, &text);
    Some((finished(text, &more), how))
}

/// Who runs a statement in the place of the code it stands in.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Runner {
    /// A closure called where it is made.
    Named,
    /// A callback, of an `F: Fn()` and of a `fn()`.
    Generic,
    Handed,
    /// The callback of a lock.
    Lock,
    /// A clause and a `drop` that have it as a closure.
    Clause,
    Drop,
    /// A task, of a scope around it, or of one that is made around it and what is after it.
    Task,
    Beside,
    /// A task that a function starts and leaves in such a scope, which is handed what it uses.
    Left,
    /// The code itself, beside a task that reads the place it writes, by the name of what is borrowed.
    Read,
    /// A function, a clause and a `drop` that are handed what it uses.
    Callee,
    Performed,
    Destroyed,
    /// The `drop` of a local of a function that is handed it.
    Ended,
}

const RUNNERS: [(Runner, &str); 21] = [
    (Runner::Named, "closure"),
    (Runner::Generic, "callback"),
    (Runner::Handed, "fn-callback"),
    (Runner::Lock, "lock"),
    (Runner::Clause, "clause-of-closure"),
    (Runner::Drop, "drop-of-closure"),
    (Runner::Task, "task"),
    (Runner::Task, "task"),
    (Runner::Beside, "task-beside"),
    (Runner::Beside, "task-beside"),
    (Runner::Left, "callees-task"),
    (Runner::Left, "callees-task"),
    (Runner::Read, "here"),
    (Runner::Read, "here"),
    (Runner::Callee, "callee"),
    (Runner::Callee, "callee"),
    (Runner::Performed, "clause"),
    (Runner::Performed, "clause"),
    (Runner::Destroyed, "drop"),
    (Runner::Ended, "callees-drop"),
    (Runner::Ended, "callees-drop"),
];

/// What a word in a statement asks of the row of who runs it.
const WANTS: [(&str, &str); 11] = [
    ("fork", "Fork"),
    ("yield_now", "Tasks"),
    ("open", "Tasks"),
    ("Box", "Alloc"),
    ("Buf", "Alloc"),
    ("rc", "Alloc"),
    ("arc", "Alloc"),
    ("push", "Alloc"),
    ("truncate", "Free"),
    ("with_lock", "Lock"),
    ("expect", "Panic"),
];

/// A function: its name, the bracket of its parameters and its body's.
type Fun = (usize, usize, usize);

/// A local that a statement uses and who runs it is handed: how, what is said before the statement
/// for it, of what type, and what stands before and after its name where its fields and where it
/// itself is asked for.
#[derive(Default)]
struct Local {
    name: String,
    before: Option<Put>,
    given: String,
    ty: String,
    field: &'static str,
    whole: (&'static str, &'static str),
}

impl Toks {
    /// The row of what runs `at`, of `f`, as ` with A, B`, or nothing.
    fn row_of(&self, f: Fun, at: Range<usize>, rng: &mut Rng) -> String {
        let clause = self.in_handler(f.0);
        let mut all: Vec<&str> = Vec::new();
        // What it does not say itself it does not need, but for what a `with` in it installs.
        let says = |w: &str| {
            !matches!(w, "Alloc" | "Free" | "Lock" | "Panic")
                || clause
                || (self.mate[f.1]..f.2).any(|k| self.is(k, w))
        };
        let mut add = |w| {
            if !all.contains(&w) && says(w) {
                all.push(w);
            }
        };
        for k in at.clone() {
            (WANTS.iter().filter(|(w, _)| self.is(k, w))).for_each(|(_, c)| add(c));
            // An index may be past the end.
            let word = |w: &str| w.starts_with(|c: char| c == '_' || c.is_alphanumeric());
            let held = matches!(self.before(k), ")" | "]") || word(self.before(k));
            if self.is(k, "[") && k > at.start && held {
                add("Panic");
            }
        }
        for (n, params, body) in self.fns() {
            if self.in_handler(n) || self.uses_called(n, at.clone()).is_empty() {
                continue;
            }
            let of = (self.mate[params]..body).skip_while(|&k| !self.is(k, "with"));
            for k in of {
                let upper = self.at(k).starts_with(|c: char| c.is_ascii_uppercase());
                if upper && !self.is(k + 1, ":") && self.before(k) != ":" {
                    add(self.at(k));
                }
            }
        }
        for e in (0..self.all.len()).filter(|&e| self.is(e, "effect")) {
            let Some(b) = self.find(e, &["{"]) else {
                continue;
            };
            let performs = |n: usize| !self.uses_called(n + 1, at.clone()).is_empty();
            if (b..self.mate[b]).any(|n| self.is(n, "fn") && performs(n)) {
                add(self.at(e + 1));
            }
        }
        // What a method asks is not told here.
        let asks =
            |k: usize| self.is(k, ".") && self.is(k + 2, "(") && !self.is(k + 1, "with_lock");
        let odds = if at.clone().any(asks) { 40 } else { 5 };
        for w in ["Alloc", "Free", "Panic"] {
            if rng.chance(odds) {
                add(w);
            }
        }
        if all.is_empty() {
            return String::new();
        }
        format!(" with {}", all.join(", "))
    }

    /// Where the local or the parameter of `f` that token `k` names is given that name, last before it.
    fn bound(&self, f: Fun, k: usize) -> Option<usize> {
        (f.1..k).rev().find(|&j| {
            let is_param = j < f.2 && self.is(j + 1, ":") && matches!(self.before(j), "(" | ",");
            self.is(j, self.at(k)) && (is_param || self.before(j) == "let")
        })
    }

    /// The type of what `at` says, as far as it can be told without the program's.
    fn told(&self, f: Fun, at: Range<usize>, deep: u32) -> Option<String> {
        if deep == 0 || at.is_empty() {
            return None;
        }
        let (lo, hi) = (at.start, at.end);
        let of = |r: Range<usize>| self.told(f, r, deep - 1);
        if self.is(lo, "&") {
            let (by, at) = if self.is(lo + 1, "mut") {
                ("&mut ", lo + 2)
            } else {
                ("&", lo + 1)
            };
            // `&mut *r` is another `r`.
            if self.is(at, "*") {
                let r = of(at + 1..hi)?;
                let inner = r.strip_prefix("&mut ").or_else(|| r.strip_prefix('&'))?;
                return Some(format!("{by}{inner}"));
            }
            return Some(format!("{by} {}", of(at..hi)?));
        }
        if hi == lo + 1 {
            let w = self.at(lo);
            return match w {
                "true" | "false" => Some("Bool".to_string()),
                _ if w.bytes().all(|c| c.is_ascii_digit()) => Some("Int".to_string()),
                _ if self.is_name(lo) => self.type_of(f, lo, deep - 1),
                _ => None,
            };
        }
        // A bracket at the end holds the rest.
        let open = self.mate[hi - 1];
        if hi - 1 <= open || open < lo {
            return None;
        }
        let ps = self.parts(open);
        let first = ps.first()?.clone();
        if open == lo {
            return match self.at(lo) {
                "[" => Some(format!("[{}; {}]", of(first)?, ps.len())),
                "(" if ps.len() > 1 => {
                    let all: Option<Vec<String>> = ps.into_iter().map(of).collect();
                    Some(format!("({})", all?.join(", ")))
                }
                _ => None,
            };
        }
        if self.is(open, "{") && open == lo + 1 {
            if self.is(lo, "Cy") {
                return Some(format!("Cy<{}>", of(first.start + 2..first.end)?));
            }
            // A struct of the program that takes no type.
            let plain = (1..self.all.len()).any(|k| {
                self.is(k, self.at(lo)) && self.before(k) == "struct" && !self.is(k + 1, "<")
            });
            return plain.then(|| self.at(lo).to_string());
        }
        let held = |c: &str| Some(format!("{c}<{}>", of(first.clone())?));
        match (self.is(open, "("), self.at(lo), open - lo) {
            (true, "Box", 4) => held("Box"),
            (true, "rc", 1) => held("Rc"),
            (true, "arc", 1) => held("Arc"),
            (true, "mutex", 1) => held("Mutex"),
            (true, "Some", 1) => held("Option"),
            (true, "cy_buf", 1) => held("Buf"),
            (true, "cy_id", 1) => of(first),
            _ => None,
        }
    }

    /// The type of the local or parameter of `f` that token `k` names.
    fn type_of(&self, f: Fun, k: usize, deep: u32) -> Option<String> {
        let at = self.bound(f, k)?;
        if at < f.2 {
            let p = self.parts(f.1).into_iter().find(|p| p.start == at)?;
            return Some(self.text(at + 2..p.end));
        }
        let eq = self.find(at, &["="])?;
        if self.is(at + 1, ":") {
            return Some(self.text(at + 2..eq));
        }
        self.told(f, eq + 1..self.find(eq, &[";"])?, deep)
    }

    /// The place that `at`, an assignment, writes: of an `&mut` of a local, by that local's name.
    fn written(&self, f: Fun, at: Range<usize>) -> Option<String> {
        let eq = self.find(at.start, &["="])?;
        let k = at.start + usize::from(self.is(at.start, "*"));
        if at.end <= eq || self.is(eq + 1, "=") || !self.is_name(k) {
            return None;
        }
        let of = self.bound(f, k).and_then(|b| self.find(b, &["="]));
        if let Some(of) = of.filter(|&of| self.is(of + 1, "&") && self.is(of + 2, "mut")) {
            let end = self.find(of, &[";"])?;
            return Some(self.text(of + 3..end) + &self.text(k + 1..eq));
        }
        Some(self.text(at.start..eq))
    }

    /// The statement at `lo`, or one that it is in, after token `at`: a task may outlive what is
    /// made in the block that starts it.
    fn outer(&self, at: usize, lo: usize, rng: &mut Rng) -> usize {
        let mut best = lo;
        while rng.chance(70) {
            let Some((st, _)) = self.around(best).and_then(|o| self.stmt(o)) else {
                break;
            };
            if st.start <= at || best <= st.start || self.is(st.start, "let") {
                break;
            }
            best = st.start;
        }
        best
    }

    /// The code `at` as it stands in who is handed `all`, each of them called `said` there: a value
    /// that is lent is read through its borrow.
    fn there(&self, at: Range<usize>, all: &[Local], said: impl Fn(&str) -> String) -> String {
        let (lo, mut out) = (at.start, String::new());
        for j in at {
            if j != lo && !self.all[j].glued {
                out.push(' ');
            }
            let w = self.at(j);
            let label = self.is(j + 1, ":") && !self.pair(j + 1, "::");
            match all.iter().find(|h| h.name == w) {
                Some(h) if self.before(j) != "." && !label => {
                    out.push_str(&if self.asks_field(j) {
                        format!("{}{}", said(w), h.field)
                    } else {
                        format!("{}{}{}", h.whole.0, said(w), h.whole.1)
                    })
                }
                _ => out.push_str(w),
            }
        }
        out
    }

    /// The locals of `f` that `at` uses, each once; `None`: the type of one is not told.
    fn used(&self, f: Fun, at: Range<usize>, rng: &mut Rng) -> Option<Vec<Local>> {
        let mut out: Vec<Local> = Vec::new();
        for k in at.clone() {
            if self.is(k, "self") {
                return None;
            }
            let label = self.is(k + 1, ":") && !self.pair(k + 1, "::");
            if !self.is_name(k) || self.is(k + 1, "(") || self.before(k) == "." || label {
                continue;
            }
            let name = self.at(k).to_string();
            if out.iter().any(|h| h.name == name) {
                continue;
            }
            let Some(b) = self.bound(f, k) else {
                // A pattern's, or a closure's parameter: of what type is not told.
                if (f.1..at.start).any(|j| self.is(j, &name) && self.before(j) != ".") {
                    return None;
                }
                continue;
            };
            if at.start <= b {
                continue;
            }
            let ty = self.type_of(f, k, 5)?;
            let written = (self.uses(k, at.clone()).iter()).any(|&u| self.writes(u));
            out.push(
                if self.uses(k, at.clone()).iter().any(|&u| self.is_ended(u)) {
                    // What is ended there is given up here.
                    Local {
                        given: name.clone(),
                        name,
                        ty,
                        ..Local::default()
                    }
                } else if ty.starts_with("&mut ") && rng.chance(50) {
                    // Itself, or a reborrow: the one is handed on, the other lent.
                    let given = if rng.chance(50) {
                        name.clone()
                    } else {
                        format!("&mut *{name}")
                    };
                    Local {
                        name,
                        given,
                        ty,
                        ..Local::default()
                    }
                } else if ty.starts_with('&') && !written && rng.chance(40) {
                    Local {
                        given: name.clone(),
                        name,
                        ty,
                        ..Local::default()
                    }
                } else {
                    let by = if written || rng.chance(60) {
                        "&mut "
                    } else {
                        "&"
                    };
                    if rng.chance(40) {
                        // One borrow deeper, in a struct that ends with the statement, or with the block.
                        let made = format!("Cy {{ t: &mut {name} }}");
                        let (before, held) = if rng.chance(50) {
                            let cy = format!("{}_{}", self.fresh("cyw"), out.len());
                            {
                                let at = self.outer(b, at.start, rng);
                                (Some(put(at..at, format!("let {cy} = {made}; "))), cy)
                            }
                        } else {
                            (None, made)
                        };
                        Local {
                            before,
                            given: format!("{by}{held}"),
                            ty: format!("{by}Cy<&mut {ty}>"),
                            name,
                            field: ".t",
                            whole: ("(*", ".t)"),
                        }
                    } else {
                        Local {
                            given: format!("{by}{name}"),
                            // `&&` is no type.
                            ty: format!("{by} {ty}"),
                            name,
                            whole: ("(*", ")"),
                            ..Local::default()
                        }
                    }
                },
            );
        }
        (1..=3).contains(&out.len()).then_some(out)
    }
}

/// The scope that the task of a step is in. The code after it yields once, as the body of a `Pool` is
/// else not beside its tasks.
const SCOPE: &str = "with Pool(slots(), 2, atomic(false)) { with Scope(open()) { ";

/// `s;` → what runs it, of `RUNNERS`, or a block's `s; …` from there to its end. How: who.
pub fn code(src: &str, surface: bool, rng: &mut Rng) -> Option<(String, String)> {
    let t = Toks::of(src, surface)?;
    let fns = t.fns();
    let f = *rng.pick(&fns)?;
    // What a carrier needs is not to be tried.
    if t.at(f.0).starts_with("cy_") || t.at(f.0).contains("__std__") || t.mate[f.2] < f.2 + 2 {
        return None;
    }
    // Half are assignments: what breaks a loan or races most often is one.
    let two =
        |k: usize| matches!(t.at(k + 1), "=" | ">") || matches!(t.before(k), "=" | "!" | "<" | ">");
    let sets: Vec<usize> = (f.2 + 1..t.mate[f.2])
        .filter(|&k| t.is(k, "=") && !two(k))
        .collect();
    let at = match rng.pick(&sets) {
        Some(&k) if rng.chance(50) => k,
        _ => f.2 + 1 + rng.below(t.mate[f.2] - f.2 - 1),
    };
    let (st, mut ended) = t.stmt(at)?;
    let (lo, mut hi) = (st.start, st.end);
    if lo < f.2 || hi <= lo || matches!(t.at(lo), "return" | "break" | "continue" | "use" | "fn") {
        return None;
    }
    // What a `let` names is asked for after it.
    if t.is(lo, "let") || rng.chance(25) {
        hi = t.mate[t.around(lo)?];
        ended = false;
    }
    let body = t.text(lo..hi);
    let end = if ended { ";" } else { "" };
    if !surface {
        let cy = t.fresh("cyf");
        let put = put(
            lo..hi,
            format!("{{ let {cy} = || -> Unit {{ {body}; () }}; {cy}(); () }}"),
        );
        return Some((ended.then(|| t.with(vec![put]))??, "closure".to_string()));
    }
    let (r, who) = *rng.pick(&RUNNERS)?;
    let row = t.row_of(f, lo..hi, rng);
    // What a function answers there, and code that has it in a local, for who answers nothing.
    let ty = if ended { None } else { t.answer(hi) };
    let to = (ty.as_ref()).map_or(String::new(), |ty| format!(" -> {ty}"));
    let code = format!("{{ {body}{end} }}");
    let (first, kept, last) = if ty.is_some() {
        (
            "let cyo = None; ",
            format!("{{ cyo = Some({code}) }}"),
            "; cyo.expect(\"c\")",
        )
    } else {
        ("", code.clone(), "")
    };
    let mut rows = Rows::new();
    let mut puts = Vec::new();
    if ty.is_some() && matches!(r, Runner::Clause | Runner::Drop) {
        t.needs(lo, &["Panic"], &mut rows);
    }
    // A number that no name of an earlier one has.
    let names = ["cyn", "_cyn", "cyf", "CyEnds", "CyDoes"];
    let k = (1..).find(|k| !names.iter().any(|w| t.has(&format!("{w}{k}"))))?;
    let mut item = String::new();
    let made = match r {
        Runner::Named => format!("{{ let cyf{k} = || {code}; cyf{k}() }}"),
        Runner::Generic => format!("cy_run(|| {code})"),
        Runner::Handed => {
            let (g, to) = if ended { ("", "") } else { ("<R>", " -> R") };
            item = format!("fn cyn{k}{g}(f: fn(){to}{row}){to}{row} {{ f() }}");
            format!("cyn{k}(|| {code})")
        }
        Runner::Lock => {
            t.needs(lo, &["Lock"], &mut rows);
            format!("mutex(0).with_lock(|_cy| {code})")
        }
        Runner::Task if !t.has("fork") => return None,
        Runner::Task => format!("fork(|| {code})"),
        Runner::Clause => {
            item = format!(
                "effect CyGo{k} {{ fn cyn{k}(); }} handler CyDoes{k}(f: fn(){row}) for CyGo{k}{row} {{ fn cyn{k}() {{ let f = self.f; f() }} }}"
            );
            format!("{first}with CyDoes{k}(|| {kept}) {{ cyn{k}() }}{last}")
        }
        Runner::Drop => {
            item = format!(
                "struct CyEnds{k}: destruct {{ f: fn(){row} }} drop{row} {{ let f = self.f; f() }}"
            );
            format!("{first}{{ let _cyn{k} = CyEnds{k} {{ f: || {kept} }}; }}{last}")
        }
        Runner::Beside => {
            // Only what a `;` ends has something after it.
            if !ended {
                return None;
            }
            let last = t.mate[t.around(lo)?];
            t.needs(lo, &["Alloc", "Reactor", "Sys", "Threads"], &mut rows);
            if t.answer(last).is_some() {
                t.needs(lo, &["Panic"], &mut rows);
            }
            puts.push(put(last..last, "} }"));
            format!("{SCOPE}fork(|| {code}); yield_now()")
        }
        Runner::Read if !ended => return None,
        Runner::Read => body.clone(),
        // A `drop` answers nothing.
        Runner::Destroyed | Runner::Ended if ty.is_some() => return None,
        Runner::Left if !ended => return None,
        Runner::Callee | Runner::Left | Runner::Performed | Runner::Destroyed | Runner::Ended => {
            let mut all = t.used(f, lo..hi, rng)?;
            // A type parameter that one of them may name is a function's too, and none of the others'.
            let generic = t.text(f.0 + 1..t.past_types(f.0 + 1));
            if !generic.is_empty() && !matches!(r, Runner::Callee | Runner::Left) {
                return None;
            }
            puts.extend(all.iter_mut().filter_map(|h| h.before.take()));
            let of = if matches!(r, Runner::Destroyed | Runner::Ended) {
                "self."
            } else {
                ""
            };
            let there = t.there(lo..hi, &all, |w| format!("{of}{w}"));
            let list = |say: &dyn Fn(&Local) -> String| {
                all.iter().map(say).collect::<Vec<String>>().join(", ")
            };
            let ps = list(&|h| format!("{}: {}", h.name, h.ty));
            let given = list(&|h| h.given.clone());
            match r {
                Runner::Left => {
                    let last = t.mate[t.around(lo)?];
                    t.needs(lo, &["Alloc", "Reactor", "Sys", "Threads"], &mut rows);
                    if t.answer(last).is_some() {
                        t.needs(lo, &["Panic"], &mut rows);
                    }
                    puts.push(put(last..last, "} }"));
                    // What the task needs is the callee's to have too.
                    let with = if row.is_empty() { " with" } else { "," };
                    item = format!(
                        "fn cyn{k}{generic}({ps}){row}{with} Fork {{ fork(|| {{ {there}{end} }}) }}"
                    );
                    format!("{SCOPE}cyn{k}({given}); yield_now()")
                }
                Runner::Callee => {
                    item = format!("fn cyn{k}{generic}({ps}){to}{row} {{ {there}{end} }}");
                    format!("cyn{k}({given})")
                }
                Runner::Performed => {
                    let names = list(&|h| h.name.clone());
                    item = format!(
                        "effect CyGo{k} {{ fn cyn{k}({ps}){to}; }} handler CyDoes{k} for CyGo{k}{row} {{ fn cyn{k}({names}) {{ {there}{end} }} }}"
                    );
                    format!("with CyDoes{k} {{ cyn{k}({given}) }}")
                }
                Runner::Ended => {
                    let same = list(&|h| format!("{0}: {0}", h.name));
                    item = format!(
                        "struct CyEnds{k}: destruct {{ {ps} }} drop{row} {{ {there}{end} }} fn cyn{k}({ps}){row} {{ let _cyn = CyEnds{k} {{ {same} }}; }}"
                    );
                    format!("cyn{k}({given})")
                }
                _ => {
                    let fields = list(&|h| format!("{}: {}", h.name, h.given));
                    item = format!(
                        "struct CyEnds{k}: destruct {{ {ps} }} drop{row} {{ {there}{end} }}"
                    );
                    format!("{{ let _cyn{k} = CyEnds{k} {{ {fields} }}; }}")
                }
            }
        }
    };
    // Any but a task may run beside one that reads the place written.
    let task = matches!(r, Runner::Beside | Runner::Left | Runner::Task);
    let beside = r == Runner::Read || ended && !task && rng.chance(25);
    let read = if beside { t.written(f, lo..hi) } else { None };
    let (made, who) = match read {
        Some(at) => {
            t.needs(lo, &["Alloc", "Reactor", "Sys", "Threads"], &mut rows);
            let beside =
                format!("{SCOPE}fork(|| {{ let _cyz = {at}; }}); yield_now(); {made}; }} }}");
            (beside, format!("{who}-beside-a-task"))
        }
        None if r == Runner::Read => return None,
        None => (made, who.to_string()),
    };
    puts.push(put(lo..hi, made));
    t.declare(rows, &mut puts);
    let text = t.with(puts)? + &item + "\n";
    let more = items(&t, &text);
    Some((finished(text, &more), who))
}

/// What the type of an impl that writes a provided method holds.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Holds {
    Nothing,
    Borrow,
    Atomic,
    Mutex,
    Owner,
}

const HOLDS: [(Holds, &str); 5] = [
    (Holds::Nothing, "nothing"),
    (Holds::Borrow, "borrow"),
    (Holds::Atomic, "atomic"),
    (Holds::Mutex, "mutex"),
    (Holds::Owner, "owner"),
];

/// What a provided method does so that its row has what the impl's own needs: a capability, and code.
const DOES: [(&str, &str); 5] = [
    ("Alloc", "let _cya = Box::new(0);"),
    ("Lock", "mutex(0).with_lock(|_cyl| {});"),
    ("Panic", "let _cyx = Some(0).expect(\"c\");"),
    ("Fork", "fork(|| {});"),
    ("Tasks", "yield_now();"),
];

/// `s;` → a call of a method that a trait provides and an impl writes itself: the impl's does `s`, or
/// keeps what `s` uses in a cell of its type, which is read after `s`. How: what the type holds, `keeps`,
/// and who calls it: the code itself, a generic function or another provided method.
pub fn over(src: &str, surface: bool, rng: &mut Rng) -> Option<(String, String)> {
    let t = Toks::of(src, surface).filter(|t| t.surface)?;
    let f = *rng.pick(&t.fns())?;
    if t.at(f.0).starts_with("cy_") || t.mate[f.2] < f.2 + 2 || t.is(f.0 + 1, "<") {
        return None;
    }
    let whole = ["return", "break", "continue", "use", "fn", "let"];
    let st = (0..16).find_map(|_| {
        let (st, ended) = t.stmt(f.2 + 1 + rng.below(t.mate[f.2] - f.2 - 1))?;
        let has = ended && st.start > f.2 && st.end > st.start;
        (has && !whole.contains(&t.at(st.start))).then_some(st)
    })?;
    let (lo, hi) = (st.start, st.end);
    let names = ["CyOv", "CyV", "cyn", "cyv"];
    let k = (1..).find(|k| !names.iter().any(|w| t.has(&format!("{w}{k}"))))?;
    let (v, what) = *rng.pick(&HOLDS)?;
    let keeps = rng.chance(35);
    let mut all = t.used(f, lo..hi, rng)?;
    let mut puts: Vec<Put> = all.iter_mut().filter_map(|h| h.before.take()).collect();
    if keeps {
        // One that `s` does not end, lent or as it is.
        let i = rng.below(all.len());
        all = vec![all.swap_remove(i)];
        if !all[0].ty.starts_with('&') {
            return None;
        }
    }
    // The first of them is in the type's field, in the place of a number.
    let lent = all[0].ty.starts_with('&');
    let held = !keeps
        && match v {
            Holds::Borrow if !lent => return None,
            Holds::Borrow => true,
            Holds::Mutex | Holds::Owner => rng.chance(50),
            _ => false,
        };
    // What is in a field as it is may be written there.
    let is_mut = held && v != Holds::Mutex || rng.chance(60);
    let by = if is_mut { "&mut " } else { "&" };
    let first = Local {
        given: "0".to_string(),
        ty: "Int".to_string(),
        ..Local::default()
    };
    let h = if held { &all[0] } else { &first };
    let (mut field, mut made) = match v {
        Holds::Nothing | Holds::Borrow => (h.ty.clone(), h.given.clone()),
        Holds::Atomic => ("Atomic<Int>".to_string(), "atomic(0)".to_string()),
        Holds::Mutex => (format!("Mutex<{}>", h.ty), format!("mutex({})", h.given)),
        Holds::Owner => (format!("Box<{}>", h.ty), format!("Box::new({})", h.given)),
    };
    let mut before = String::new();
    let mut caps: Vec<String> = Vec::new();
    let mut need = |c: &str| {
        if !caps.iter().any(|x| x == c) {
            caps.push(c.to_string());
        }
    };
    let mut body;
    let mut after = String::new();
    // What the trait's may do as well, which knows none of the type's fields.
    let mut same = String::new();
    if keeps {
        let h = &all[0];
        // A cell of its own, or one that it borrows; or a place that holds it as it is.
        let cell = format!("Option<{}>", h.ty);
        let it = match v {
            Holds::Mutex | Holds::Borrow => {
                need("Lock");
                field = format!("Mutex<{cell}>");
                made = "mutex(None)".to_string();
                if v == Holds::Borrow {
                    before = format!("let cym{k} = {made}; ");
                    (field, made) = (format!("&{field}"), format!("&cym{k}"));
                }
                body = format!("self.t.with_lock(|cyt| {{ *cyt = Some({}); }});", h.name);
                "(*cyt)"
            }
            _ if !is_mut => return None,
            Holds::Owner => {
                (field, made) = (format!("Box<{cell}>"), "Box::new(None)".to_string());
                body = format!("*self.t = Some({});", h.name);
                "(*cyv.t)"
            }
            _ => {
                (field, made) = (cell, "None".to_string());
                body = format!("self.t = Some({});", h.name);
                "cyv.t"
            }
        };
        let it = it.replace("cyv", &format!("cyv{k}"));
        let of = h.ty.trim_start_matches("&mut ").trim_start_matches('&');
        let plain = matches!(of.trim(), "Int" | "Bool" | "u8" | "usize" | "u32" | "u64");
        let read = if plain { "**cyx" } else { "&**cyx" };
        after = format!("if let Some(cyx) = &{it} {{ let _cyz = {read}; }}");
        if it == "(*cyt)" {
            after = format!("cyv{k}.t.with_lock(|cyt| {{ {after} }})");
        }
    } else {
        let row = t.row_of(f, lo..hi, rng);
        row.trim_start_matches(" with ")
            .split(", ")
            .filter(|c| !c.is_empty())
            .for_each(&mut need);
        let first = held.then(|| all[0].name.clone());
        let there = t.there(lo..hi, &all, |w| match v {
            _ if first.as_deref() != Some(w) => w.to_string(),
            Holds::Mutex => "(*cyt)".to_string(),
            Holds::Owner => "(*self.t)".to_string(),
            _ => "self.t".to_string(),
        });
        same = format!("{there};");
        body = same.clone();
        if v == Holds::Mutex && held {
            need("Lock");
            body = format!("self.t.with_lock(|cyt| {{ {body} }});");
        } else if v == Holds::Atomic && rng.chance(50) {
            body = format!("self.t.store(1, SeqCst); {body}");
        }
    }
    let ps = &all[usize::from(held)..];
    // Each by its type, or by a parameter of the trait, which an op of it may take.
    let open: Vec<bool> = ps.iter().map(|_| rng.chance(30)).collect();
    let takes = rng.chance(60);
    let list = |say: &dyn Fn(usize, &Local) -> Option<String>| {
        (ps.iter().enumerate())
            .filter_map(|(i, h)| say(i, h))
            .collect::<Vec<String>>()
    };
    let gens = list(&|i, _| open[i].then(|| format!("CyA{i}")));
    let args = list(&|i, h| open[i].then(|| h.ty.clone()));
    let angle = |of: &[String]| match of {
        [] => String::new(),
        _ => format!("<{}>", of.join(", ")),
    };
    let sig = |own: bool| {
        list(&|i, h| {
            let ty = if open[i] && !own {
                format!("CyA{i}")
            } else {
                h.ty.clone()
            };
            Some(format!(", {}: {ty}", h.name))
        })
        .concat()
    };
    let op = |own: bool| {
        let ps = list(&|i, h| {
            open[i].then(|| {
                let ty = if own { h.ty.clone() } else { format!("CyA{i}") };
                format!(", {}: & {ty}", h.name)
            })
        });
        format!("fn cyp{k}({by}self{})", ps.concat())
    };
    let row = if caps.is_empty() {
        String::new()
    } else {
        format!(" with {}", caps.join(", "))
    };
    // What the trait's does: the same, or no more than its row says and its op may.
    let mut less = String::new();
    if !held && !keeps && gens.is_empty() && rng.chance(60) {
        less = same;
    } else {
        for c in &caps {
            let (_, code) = DOES.iter().find(|(w, _)| w == c)?;
            less.push_str(code);
            less.push(' ');
        }
        if takes && rng.chance(75) {
            let ps = list(&|i, h| open[i].then(|| format!("&{}", h.name)));
            less.push_str(&format!("self.cyp{k}({});", ps.join(", ")));
        }
    }
    let (g, a) = (angle(&gens), angle(&args));
    let given = ps.iter().map(|h| h.given.clone()).collect::<Vec<_>>();
    let names = list(&|_, h| Some(h.name.clone())).join(", ");
    let mut item = format!("struct CyV{k} {{ t: {field} }} trait CyOv{k}{g} {{ ");
    if takes {
        item.push_str(&format!("{}; ", op(false)));
    }
    item.push_str(&format!(
        "fn cyn{k}({by}self{}){row} {{ {less} }} ",
        sig(false)
    ));
    let (call, who) = match rng.below(20) {
        0..8 => (format!("cyv{k}.cyn{k}({})", given.join(", ")), ""),
        8..16 => {
            let mut all = vec![format!("CyS: CyOv{k}{g}")];
            all.extend(gens.iter().cloned());
            let of = format!("fn cyg{k}{}(cys: {by}CyS{}){row}", angle(&all), sig(false));
            item.push_str(&format!("}} {of} {{ cys.cyn{k}({names}) "));
            let given = [vec![format!("{by}cyv{k}")], given].concat();
            (format!("cyg{k}({})", given.join(", ")), "-by-generic")
        }
        _ => {
            let of = format!("fn cyr{k}({by}self{}){row}", sig(false));
            item.push_str(&format!("{of} {{ self.cyn{k}({names}) }} "));
            (
                format!("cyv{k}.cyr{k}({})", given.join(", ")),
                "-by-provided",
            )
        }
    };
    item.push_str(&format!("}} impl CyOv{k}{a} for CyV{k} {{ "));
    if takes {
        item.push_str(&format!("{} {{}} ", op(true)));
    }
    item.push_str(&format!(
        "fn cyn{k}({by}self{}){row} {{ {body} }} }}",
        sig(true)
    ));
    let mut rows = Rows::new();
    // A task's scope is around the statement already.
    let mut caps: Vec<&'static str> = (["Alloc", "Lock", "Panic"].into_iter())
        .filter(|w| caps.iter().any(|c| c == w))
        .collect();
    if v == Holds::Owner {
        caps.push("Alloc");
    }
    t.needs(lo, &caps, &mut rows);
    let call = format!("{before}let cyv{k} = CyV{k} {{ t: {made} }}; {call}");
    if keeps {
        puts.push(put(lo..lo, format!("{call};")));
        puts.push(put(hi..hi, format!("; {after}")));
    } else {
        puts.push(put(lo..hi, format!("{{ {call}; }}")));
    }
    t.declare(rows, &mut puts);
    let text = t.with(puts)? + &item + "\n";
    let more = items(&t, &text);
    let how = format!("{what}{}{who}", if keeps { "-keeps" } else { "" });
    Some((finished(text, &more), how))
}
