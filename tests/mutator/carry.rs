//! `carry-local` and `carry-param`: what a local or a parameter names goes into a carrier (a struct,
//! a tuple, an array, a `Buf`, an `Option`, a `Box`, an `Rc`, a `Mutex`), by value or by `&mut`, and
//! every use of it reads it there. A rule told of a local is often not told of the same storage
//! behind an element or a field.
//!
//! They edit a program's tokens, on the surface and in Core W alike, reading names and brackets and no
//! types; `selfhost/fuzz/carry.weir` has the same two, by the same names, for the self-hosted checker.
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
}

use Carrier::*;

const CARRIERS: [Carrier; 8] = [Struct, Tuple, Array, Buf, Opt, Boxed, Rc, Mutex];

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
        }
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
        }
    }

    /// The capabilities that making it and reaching into it take.
    fn caps(self, slice: bool) -> &'static [&'static str] {
        match self {
            Struct | Tuple => &[],
            Array if slice => &["Panic"],
            Array => &[],
            Buf => &["Alloc", "Panic"],
            Opt => &["Panic"],
            Boxed | Rc => &["Alloc"],
            Mutex => &["Lock"],
        }
    }
}

/// The items that a carrier needs and `t` lacks.
fn items(t: &Toks, all: &[&str]) -> String {
    let mut out = String::new();
    let wants = |w: &str| all.iter().any(|a| a.contains(w)) && !t.has(w);
    if wants("Cy") {
        out.push_str("struct Cy<T> { t: T }\n");
    }
    if wants("cy_buf") {
        out.push_str(
            "fn cy_buf<T>(x: T) -> Buf<T> with Alloc { let b: Buf<T> = Buf::new(); b.push(x); b }\n",
        );
        if !(0..t.all.len()).any(|k| t.is(k, "use") && t.uses_word(k, "Buf")) {
            out.push_str("use std::buf::{Buf};\n");
        }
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
    // As what `p` stands for it.
    let of = match c {
        Mutex => 0,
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
    );
    let text = t.with(puts)?;
    let more = items(&t, &[&text]);
    Some((finished(text, &more), how))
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
        *rng.pick(&[Struct, Struct, Tuple, Array, Opt, Boxed, Buf])?
    } else {
        Struct
    };
    let (by, borrow) = *rng.pick(&[("", ""), ("-by-ref", "&"), ("-by-mut", "&mut ")])?;
    let slice = !borrow.is_empty() && matches!(c, Array | Buf) && rng.chance(50);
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
    );
    if !surface {
        let more = core_struct(&t, &ty);
        return Some((text + &more, how));
    }
    let more = items(&t, &[&text]);
    Some((finished(text, &more), how))
}
