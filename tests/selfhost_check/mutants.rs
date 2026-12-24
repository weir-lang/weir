//! Small mutants of Core W text: a token or a list's element changed, dropped, doubled or swapped.
//! Unlike `tests/mutator/`, whose edits aim at programs `weir check` still accepts, these aim at
//! what a rule of declarations and types refuses, so they are edits of the text, untyped.

use std::ops::Range;

use crate::common::Rng;

const TYPES: [&str; 8] = ["Int", "Bool", "Str", "char", "Unit", "u8", "i32", "u32"];
const ENDS: [&str; 3] = ["destroy", "forget", "discard"];
const KINDS: [&str; 6] = ["tail", "fallible", "raise", "once", "linear", "terminal"];
const FLAGS: [&str; 8] = [
    "copy", "fix", "portable", "shared", "strict", "cross", "mut", "quiet",
];
const EFFECTS: [&str; 6] = ["Alloc", "Free", "Panic", "Throw", "Threads", "Lock"];

/// Names one of which is written where another was meant.
const ALIKE: [&[&str]; 17] = [
    &["add", "sub", "mul", "div", "rem", "shl", "shr"],
    &["checked_add", "checked_sub", "checked_mul"],
    &["bit_and", "bit_or", "bit_xor"],
    &["from", "try_from", "wrap", "sat", "nearest"],
    &["arena", "tracked", "pool"],
    &["alloc_ref", "leak_ref", "gen_new"],
    &["rc", "arc"],
    &["replace", "swap"],
    &["array_get", "array_ref", "array_mut"],
    &["array_view", "array_view_mut"],
    &["ptr_ref", "ptr_mut", "ptr_read"],
    &["resume", "cancel"],
    &["break", "continue"],
    &["Some", "Ok", "Err", "None"],
    &["+%", "-%", "*%"],
    &["==", "<", "&&"],
    &["forget", "destruct", "linear"],
];

/// Words no edit takes for the name of a variable.
const WORDS: [&str; 34] = [
    "fn", "let", "if", "else", "match", "loop", "while", "with", "finally", "for", "return",
    "break", "continue", "resume", "cancel", "abort", "on_abort", "move", "unsafe", "par", "in",
    "as", "use", "pub", "op", "drop", "region", "self", "home", "heap", "_", "true", "false",
    "const",
];

/// A program as its tokens, the space between them included and the comments left out.
struct Text {
    toks: Vec<String>,
    /// The tokens that are not space.
    seen: Vec<usize>,
}

fn is_word(t: &str) -> bool {
    t.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
}

/// How many bytes of `s` its first token takes.
fn first(s: &str) -> usize {
    let b = s.as_bytes();
    let run = |from: usize, f: &dyn Fn(char) -> bool| {
        from + s[from..].find(|c| !f(c)).unwrap_or(s.len() - from)
    };
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let quote = if b[0] == b'b' { 1 } else { 0 };
    if let Some(&q @ (b'"' | b'\'')) = b.get(quote) {
        let mut i = quote + 1;
        while i < b.len() && b[i] != q {
            i += if b[i] == b'\\' { 2 } else { 1 };
        }
        return (i + 1).min(b.len());
    }
    if s.starts_with("//") {
        return run(0, &|c| c != '\n');
    }
    if b[0].is_ascii_whitespace() {
        return run(0, &char::is_whitespace);
    }
    if b[0].is_ascii_digit() {
        let whole = run(0, &word);
        let part = b.get(whole) == Some(&b'.') && b.get(whole + 1).is_some_and(u8::is_ascii_digit);
        return if part { run(whole + 1, &word) } else { whole };
    }
    if is_word(s) {
        return run(0, &word);
    }
    const LONG: [&str; 12] = [
        "->", "=>", "::", "&&", "||", "+%", "-%", "*%", "==", "!=", "<=", ">=",
    ];
    if LONG.iter().any(|l| s.starts_with(l)) {
        return 2;
    }
    s.chars().next().map_or(1, char::len_utf8)
}

impl Text {
    fn new(src: &str) -> Text {
        let (mut toks, mut rest) = (Vec::new(), src);
        while !rest.is_empty() {
            let (t, after) = rest.split_at(first(rest));
            if !t.starts_with("//") {
                toks.push(t.to_string());
            }
            rest = after;
        }
        let seen = (0..toks.len())
            .filter(|&i| !toks[i].trim().is_empty())
            .collect();
        Text { toks, seen }
    }

    /// The token `d` past `i`, space aside; empty past an end.
    fn near(&self, i: usize, d: isize) -> &str {
        let at = self.seen.binary_search(&i).expect("not space");
        let k = at.checked_add_signed(d).and_then(|k| self.seen.get(k));
        k.map_or("", |&k| &self.toks[k])
    }

    fn all(&self, keep: impl Fn(usize) -> bool) -> Vec<usize> {
        self.seen.iter().copied().filter(|&i| keep(i)).collect()
    }

    fn words(&self, keep: impl Fn(&str, usize) -> bool) -> Vec<usize> {
        self.all(|i| is_word(&self.toks[i]) && keep(&self.toks[i], i))
    }

    fn text(&self, r: &Range<usize>) -> String {
        self.toks[r.clone()].concat()
    }

    fn cut(&mut self, r: Range<usize>) {
        self.toks[r].iter_mut().for_each(String::clear);
    }

    /// The names declared after one of `heads`.
    fn declared(&self, heads: &[&str]) -> Vec<String> {
        let at = self.words(|_, i| heads.contains(&self.near(i, -1)));
        at.into_iter().map(|i| self.toks[i].clone()).collect()
    }

    /// The parts of each bracket `open` that `ends` ends, at its own depth: the elements of a
    /// list, and with `;` the statements of a block. The last part is among them for a list.
    fn parts(&self, open: &str, ends: &str) -> Vec<Vec<Range<usize>>> {
        let mut out = Vec::new();
        for i in self.all(|i| self.toks[i] == open) {
            let (mut depth, mut from, mut parts, mut other) = (0, i + 1, Vec::new(), false);
            for (j, tok) in self.toks.iter().enumerate().skip(i) {
                match tok.as_str() {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => depth -= 1,
                    t if depth == 1 && t == ends => {
                        parts.push(from..j);
                        from = j + 1;
                    }
                    ";" if depth == 1 => other = true,
                    _ => (),
                }
                if depth == 0 {
                    if ends == "," {
                        parts.push(from..j);
                    }
                    break;
                }
            }
            parts.retain(|p| !self.text(p).trim().is_empty());
            if !other && !parts.is_empty() {
                out.push(parts);
            }
        }
        out
    }

    fn statements(&self) -> Vec<Range<usize>> {
        self.parts("{", ";").concat()
    }

    /// Whether the word at `i` is written as a type.
    fn is_type(&self, i: usize) -> bool {
        [":", "->", "<", "&"].contains(&self.near(i, -1))
    }

    /// One of `at` is another of `to`.
    fn change(&mut self, at: &[usize], to: &[String], rng: &mut Rng) {
        let Some(&i) = rng.pick(at) else { return };
        let to: Vec<&String> = to.iter().filter(|t| **t != self.toks[i]).collect();
        if let Some(t) = rng.pick(&to) {
            self.toks[i] = (*t).clone();
        }
    }

    /// One element of a list of `open` is dropped, doubled, or swapped with another.
    fn element(&mut self, open: &str, rng: &mut Rng) {
        let lists = self.parts(open, ",");
        let Some(l) = rng.pick(&lists) else { return };
        let Some(e) = rng.pick(l).cloned() else {
            return;
        };
        match rng.below(3) {
            0 => {
                let after = self.toks.get(e.end).is_some_and(|t| t == ",");
                self.cut(e.start..e.end + usize::from(after));
            }
            1 => {
                let twice = format!("{}, ", self.text(&e));
                self.toks[e.start].insert_str(0, &twice);
            }
            _ => self.swap(e, l[rng.below(l.len())].clone()),
        }
    }

    fn swap(&mut self, a: Range<usize>, b: Range<usize>) {
        if a == b {
            return;
        }
        let (u, v) = (self.text(&a), self.text(&b));
        self.cut(a.clone());
        self.cut(b.clone());
        self.toks[a.start] = v;
        self.toks[b.start] = u;
    }

    /// Writes one of `what` before a statement.
    fn before(&mut self, what: &[String], rng: &mut Rng) {
        let at = self.statements();
        if let (Some(s), Some(w)) = (rng.pick(&at), rng.pick(what)) {
            self.toks[s.start].insert_str(0, w);
        }
    }
}

fn owned(names: &[&str]) -> Vec<String> {
    names.iter().map(|n| n.to_string()).collect()
}

type Edit = fn(&mut Text, &mut Rng);

const EDITS: [(&str, Edit); 22] = [
    ("type", |x, rng| {
        let own = x.declared(&["struct", "enum"]);
        let at = x.words(|t, i| TYPES.contains(&t) || own.iter().any(|o| o == t) && x.is_type(i));
        x.change(&at, &[owned(&TYPES), own.clone(), own].concat(), rng)
    }),
    ("result", |x, rng| {
        let at = x.words(|_, i| x.near(i, -1) == "->");
        x.change(&at, &owned(&["Unit", "Int", "Bool", "&Int", "!"]), rng)
    }),
    ("wrap", |x, rng| {
        let at = x.words(|t, i| x.is_type(i) && t.starts_with(char::is_uppercase));
        let with = [
            "&",
            "&mut ",
            "Box[heap] ",
            "Box[_] ",
            "Rc[heap] ",
            "Array[2] ",
        ];
        if let (Some(&i), Some(w)) = (rng.pick(&at), rng.pick(&with)) {
            x.toks[i].insert_str(0, w);
        }
    }),
    ("borrow", |x, rng| {
        let at = x.all(|i| x.toks[i] == "&" || x.toks[i] == "mut" && x.near(i, -1) == "&");
        if let Some(&i) = rng.pick(&at) {
            x.toks[i] = if x.toks[i] == "&" && rng.chance(60) {
                "&mut "
            } else {
                ""
            }
            .to_string();
        }
    }),
    ("deref", |x, rng| {
        let at = x.all(|i| x.toks[i] == "*" && ["(", ",", "=", "{", ";"].contains(&x.near(i, -1)));
        x.change(&at, &[String::new()], rng)
    }),
    ("region", |x, rng| {
        let at = x.words(|_, i| {
            ["[", ","].contains(&x.near(i, -1)) && ["]", ",", ";"].contains(&x.near(i, 1))
        });
        let mut to = owned(&["heap", "_", "home"]);
        to.extend(at.iter().map(|&i| x.toks[i].clone()));
        x.change(&at, &to, rng)
    }),
    ("bracket", |x, rng| x.element("[", rng)),
    ("argument", |x, rng| x.element("(", rng)),
    ("field or arm", |x, rng| x.element("{", rng)),
    ("alike", |x, rng| {
        let at = x.all(|i| ALIKE.iter().any(|g| g.contains(&x.toks[i].as_str())));
        let Some(&i) = rng.pick(&at) else { return };
        let to = ALIKE
            .iter()
            .find(|g| g.contains(&x.toks[i].as_str()))
            .expect("of a group");
        x.change(&[i], &owned(to), rng)
    }),
    ("kind", |x, rng| {
        let at = x.words(|t, _| KINDS.contains(&t));
        x.change(&at, &owned(&KINDS), rng)
    }),
    ("flag", |x, rng| {
        if rng.chance(50) {
            let at = x.words(|t, _| FLAGS.contains(&t));
            x.change(&at, &[String::new()], rng)
        } else {
            let at = x.words(|t, i| ALIKE[16].contains(&t) || t != "op" && x.near(i, -2) == "for");
            if let (Some(&i), Some(f)) = (rng.pick(&at), rng.pick(&FLAGS)) {
                x.toks[i].push_str(&format!(" {f}"));
            }
        }
    }),
    ("effect", |x, rng| {
        let own = x.declared(&["effect"]);
        let to = [own.clone(), own, owned(&EFFECTS)].concat();
        let at = x.words(|t, i| {
            to.iter().any(|e| e == t) && [":", "for", "with", ","].contains(&x.near(i, -1))
        });
        x.change(&at, &to, rng)
    }),
    ("end", |x, rng| {
        let at =
            x.words(|t, i| ENDS.contains(&t) && [";", "{", "}", "=>"].contains(&x.near(i, -1)));
        x.change(&at, &owned(&ENDS), rng)
    }),
    ("drop", |x, rng| {
        let at = x.statements();
        if let Some(s) = rng.pick(&at) {
            x.cut(s.start..s.end + 1);
        }
    }),
    ("double", |x, rng| {
        let at = x.statements();
        if let Some(s) = rng.pick(&at) {
            let t = x.text(s);
            x.toks[s.end].push_str(&format!("{t};"));
        }
    }),
    ("move", |x, rng| {
        let blocks = x.parts("{", ";");
        if let Some(b) = rng.pick(&blocks) {
            x.swap(b[rng.below(b.len())].clone(), b[rng.below(b.len())].clone())
        }
    }),
    ("use", |x, rng| {
        let locals = x.declared(&["let"]);
        if let Some(n) = rng.pick(&locals) {
            let uses = [
                format!(" let q0 = {n};"),
                format!(" let q0 = &{n};"),
                format!(" let q0 = &mut {n};"),
                format!(" destroy {n};"),
            ];
            x.before(&uses, rng)
        }
    }),
    ("exit", |x, rng| {
        let exits = [" return ();", " return 0;", " break;", " abort(0);"];
        x.before(&owned(&exits), rng)
    }),
    ("name", |x, rng| {
        let at = x.words(|t, i| {
            t.starts_with(char::is_lowercase)
                && !WORDS.contains(&t)
                && !["let", "fn", ".", "op"].contains(&x.near(i, -1))
                && ![":", "("].contains(&x.near(i, 1))
        });
        let to: Vec<String> = at.iter().map(|&i| x.toks[i].clone()).collect();
        x.change(&at, &to, rng)
    }),
    ("call", |x, rng| {
        let at = x.words(|t, i| {
            t.starts_with(char::is_lowercase)
                && !WORDS.contains(&t)
                && !["fn", "op"].contains(&x.near(i, -1))
                && !KINDS.contains(&x.near(i, -1))
                && x.near(i, 1) == "("
        });
        let to: Vec<String> = at.iter().map(|&i| x.toks[i].clone()).collect();
        x.change(&at, &to, rng)
    }),
    ("literal", |x, rng| {
        let at = x.all(|i| x.toks[i].starts_with(|c: char| c.is_ascii_digit()));
        let to = ["0", "1u8", "true", "()", "300u8", "1.5", "\"s\"", "1usize"];
        x.change(&at, &owned(&to), rng)
    }),
];

/// The mutant of `src` that `seed` names, and the edits that made it, two one time in five; `None`
/// when none of thirty tries changes it.
pub fn mutant(src: &str, seed: u64) -> Option<(String, String)> {
    let mut rng = Rng::new(seed);
    let plain = Text::new(src).toks.concat();
    (0..30).find_map(|_| {
        let (mut text, mut names) = (plain.clone(), Vec::new());
        for _ in 0..if rng.chance(80) { 1 } else { 2 } {
            let (name, edit) = EDITS[rng.below(EDITS.len())];
            let mut x = Text::new(&text);
            edit(&mut x, &mut rng);
            text = x.toks.concat();
            names.push(name);
        }
        (text != plain).then(|| (names.join(" and "), text))
    })
}
