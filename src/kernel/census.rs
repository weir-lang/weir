//! The census, `weir kernel --coverage`: the writer run with a `Tally`, which notes every
//! construct outside the fragment against the item it is written in and goes on, and the
//! `Coverage` it leaves, read for each function's report and for the std items the user's items
//! reach (`cut_to_reach`).

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use super::{Outside, W, kept_effect, kept_handler, outside, place_of, user};
use crate::check::Literals;
use crate::syntax::{CapParam, FileId, Program, SourceMap, Span, StructDecl};

/// One item of a census (`coverage`): its kind and name, where it is declared, each construct
/// outside the fragment written in it (each `what` once, at its first place), and the names it
/// mentions (callees, types, variants' enums, handlers, effects, consts).
struct Item<'p> {
    kind: &'static str,
    name: &'p str,
    span: Span,
    outside: Vec<Outside>,
    names: Vec<String>,
}

/// A program's census: its items, and what is outside the fragment in no item (package
/// interfaces, a repeated variant name).
pub struct Coverage<'p> {
    items: Vec<Item<'p>>,
    program: Vec<Outside>,
    std_files: &'p [FileId],
}

/// The census as the writer keeps it: the items by declaration, and the one being written.
pub(super) struct Tally<'p> {
    items: Vec<Item<'p>>,
    by_span: HashMap<Span, usize>,
    at: Option<usize>,
    program: Vec<Outside>,
}

impl<'p> Tally<'p> {
    /// An item per declaration the export writes or refuses.
    fn new(prog: &'p Program) -> Tally<'p> {
        let mut items = Vec::new();
        let mut add = |kind, name: &'p str, span| {
            items.push(Item {
                kind,
                name,
                span,
                outside: Vec::new(),
                names: Vec::new(),
            })
        };
        for e in prog.effects.iter().filter(|e| kept_effect(e)) {
            add("effect", &e.name, e.span);
        }
        for b in prog.limits.iter().filter(|b| user(b.span)) {
            add("limit", &b.name, b.span);
        }
        for x in &prog.externs {
            add("extern", &x.name, x.span);
        }
        for c in &prog.consts {
            add("const", &c.name, c.span);
        }
        for s in prog.structs.iter().filter(|s| user(s.span)) {
            add("struct", &s.name, s.span);
        }
        for e in prog.enums.iter().filter(|e| user(e.span)) {
            add("enum", &e.name, e.span);
        }
        for h in prog.handlers.iter().filter(|h| kept_handler(h)) {
            add("handler", &h.name, h.span);
        }
        for f in prog.fns.iter().filter(|f| user(f.span)) {
            add("fn", &f.name, f.span);
        }
        for c in &prog.canons {
            add("canon", &c.effect, c.span);
        }
        let mut by_span = HashMap::new();
        for (i, it) in items.iter().enumerate() {
            by_span.entry(it.span).or_insert(i);
        }
        Tally {
            items,
            by_span,
            at: None,
            program: Vec::new(),
        }
    }

    pub(super) fn note(&mut self, o: Outside) {
        let list = match self.at {
            Some(i) => &mut self.items[i].outside,
            None => &mut self.program,
        };
        if !list.iter().any(|p| p.what == o.what) {
            list.push(o);
        }
    }

    /// The item being written becomes the one declared at `at` (none: the program's).
    pub(super) fn enter(&mut self, at: Option<Span>) {
        self.at = at.and_then(|s| self.by_span.get(&s).copied());
    }

    /// The item being written names `n`.
    pub(super) fn name(&mut self, n: &str) {
        if let Some(i) = self.at {
            self.items[i].names.push(n.to_string());
        }
    }

    /// The census of a program whose std modules are `std_files`.
    fn into_coverage(self, std_files: &'p [FileId]) -> Coverage<'p> {
        Coverage {
            items: self.items,
            program: self.program,
            std_files,
        }
    }
}

/// The declaration whose capability parameter is at `at`: a function, a handler or a struct's
/// drop glue.
fn cap_owner(prog: &Program, at: Span) -> Option<Span> {
    let has = |cs: &[CapParam]| cs.iter().any(|c| c.span == at);
    let glue = |s: &StructDecl| s.drop.as_ref().is_some_and(|d| has(&d.caps));
    (prog.fns.iter().find(|f| has(&f.caps)).map(|f| f.span))
        .or_else(|| (prog.handlers.iter().find(|h| has(&h.caps))).map(|h| h.span))
        .or_else(|| prog.structs.iter().find(|s| glue(s)).map(|s| s.span))
}

/// The census of `prog` (`export`'s arguments): every construct outside the fragment, each
/// against the item it is written in, where `export` stops at the first.
pub fn coverage<'p>(
    prog: &'p Program,
    sm: &'p SourceMap,
    unused: &[Span],
    literals: Option<&'p Literals>,
) -> Coverage<'p> {
    W::new(
        prog,
        prog,
        sm,
        literals,
        Some(RefCell::new(Tally::new(prog))),
    )
    .census(unused)
}

impl Coverage<'_> {
    /// Each item's index by its name (a `canon` has none), the first declaration of a name.
    fn by_name(&self) -> HashMap<&str, usize> {
        let mut by_name = HashMap::new();
        for (i, it) in self.items.iter().enumerate() {
            if it.kind != "canon" {
                by_name.entry(it.name).or_insert(i);
            }
        }
        by_name
    }

    /// Which items `from` name, directly or through others, `from` included.
    fn closure(&self, by_name: &HashMap<&str, usize>, from: &[usize]) -> Vec<bool> {
        let mut seen = vec![false; self.items.len()];
        let mut work = from.to_vec();
        for &i in from {
            seen[i] = true;
        }
        while let Some(j) = work.pop() {
            for n in &self.items[j].names {
                if let Some(&k) = by_name.get(n.as_str())
                    && !seen[k]
                {
                    seen[k] = true;
                    work.push(k);
                }
            }
        }
        seen
    }

    /// The items item `i` names, directly or through others, itself left out, in program order.
    fn reach(&self, by_name: &HashMap<&str, usize>, i: usize) -> Vec<usize> {
        let seen = self.closure(by_name, &[i]);
        (0..seen.len()).filter(|&k| seen[k] && k != i).collect()
    }

    /// The declarations of the std items the items of the user's files reach (`cut_to_reach`).
    pub(super) fn std_reached(&self) -> HashSet<Span> {
        let std = |s: Span| self.std_files.contains(&s.file);
        let from: Vec<usize> = (0..self.items.len())
            .filter(|&i| !std(self.items[i].span))
            .collect();
        let seen = self.closure(&self.by_name(), &from);
        (self.items.iter().zip(seen))
            .filter(|(it, seen)| *seen && std(it.span))
            .map(|(it, _)| it.span)
            .collect()
    }

    /// `weir kernel --coverage`'s report. Per function of the program's own files (neither
    /// std's nor the prelude's): `inside`, or `outside` and a line per construct that keeps it
    /// there: in its own declaration, `via` an item it reaches, or in no item (`program`). Then
    /// how many are inside.
    pub fn render(&self, sm: &SourceMap) -> String {
        let by_name = self.by_name();
        let own = |s: Span| user(s) && !self.std_files.contains(&s.file);
        let mut out = String::new();
        let (mut fns, mut inside) = (0, 0);
        for (i, f) in self.items.iter().enumerate() {
            if f.kind != "fn" || !own(f.span) {
                continue;
            }
            fns += 1;
            let mut lines = Vec::new();
            for o in &f.outside {
                lines.push(format!("{} ({})", o.what, place_of(sm, o.span)));
            }
            for k in self.reach(&by_name, i) {
                let it = &self.items[k];
                for o in &it.outside {
                    lines.push(format!(
                        "via {} `{}` ({}): {} ({})",
                        it.kind,
                        it.name,
                        place_of(sm, it.span),
                        o.what,
                        place_of(sm, o.span)
                    ));
                }
            }
            for o in &self.program {
                lines.push(format!("program: {}", o.what));
            }
            let at = place_of(sm, f.span);
            if lines.is_empty() {
                inside += 1;
                let _ = writeln!(out, "fn {} ({at}): inside", f.name);
            } else {
                let _ = writeln!(out, "fn {} ({at}): outside", f.name);
                for l in lines {
                    let _ = writeln!(out, "  {l}");
                }
            }
        }
        let _ = writeln!(out, "inside: {inside} of {fns} functions");
        out
    }
}

impl<'p> W<'p> {
    /// A census's run (`coverage`): each unused capability parameter noted against its
    /// declaration, then the program written; what the census noted.
    fn census(mut self, unused: &[Span]) -> Coverage<'p> {
        let prog = self.prog;
        for &at in unused {
            self.enter(cap_owner(prog, at));
            self.note(outside("unused capability parameter (R-UnusedCap)", at));
        }
        self.program().expect("a census refuses nothing");
        let tally = self.tally.expect("a census").into_inner();
        tally.into_coverage(&prog.std_files)
    }
}
