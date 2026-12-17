//! Functions whose IR is the same (decision 15003). Monomorphization makes an instance per type
//! arguments, capabilities and closure literals, and instances that differ only in what their
//! callers know (`Buf<usize>`'s and `Buf<u64>`'s `get`, a helper instantiated under two handler
//! instances that it never calls) lower to the same text. Before clang compiles the module, each
//! group of such functions keeps one definition, the first in the module, and every name of the
//! others names it, as LLVM's MergeFunctions and a linker's identical code folding do, but
//! before the code generator spends time on the copies.
//!
//! Two functions are the same when their texts are equal with every name of one of the
//! program's functions (`@w.…`, a step function's `@w.….direct`) read as that function's group:
//! the coarsest such grouping, found by refining one grouping by the text alone until the groups
//! of the names each function's text holds split no group further. A function's text holds its
//! `define` line, so its signature, attributes (its CPU features' `"target-features"`, its
//! inlining, its claims' `range`s) and calling convention are equal too, and its result's and
//! parameters' types by name. A function whose address is taken (named by anything but a call,
//! itself included) keeps its own definition, so no two function pointers that differed become
//! equal. With debug locations nothing is shared: each function's subprogram names it.

use std::ops::Range;

use crate::fxhash::{FxMap, FxSet};

/// A name of one of the program's functions in IR text, `@w.…`, or of its direct step
/// (`@w.….direct`), from its `@` to its end.
pub(super) struct Named {
    pub at: Range<usize>,
    pub func: usize,
    pub direct: bool,
}

/// The names of the program's functions (`index`) in `text`, in order; offsets are `text`'s.
/// A `char` pattern searches by `memchr`.
fn named<'t>(text: &'t str, index: &'t FxMap<&str, usize>) -> impl Iterator<Item = Named> + 't {
    text.match_indices('@').filter_map(move |(at, _)| {
        let rest = text[at + 1..].strip_prefix("w.")?;
        let len = (rest.find(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.')))
            .unwrap_or(rest.len());
        let end = at + 3 + len;
        let name = &text[at + 1..end];
        let (func, direct) = match index.get(name) {
            Some(&f) => (f, false),
            None => (*index.get(name.strip_suffix(".direct")?)?, true),
        };
        Some(Named {
            at: at..end,
            func,
            direct,
        })
    })
}

/// The names of the program's functions in the module's text, read once for what leaves
/// functions out, groups them and renames: in function `i`'s definition (`fns[i]`) and in C
/// `main`'s, each in order, offsets the text's.
pub(super) struct Refs {
    pub fns: Vec<Vec<Named>>,
    pub main: Vec<Named>,
}

impl Refs {
    /// `text` holds function `i`'s definition at `spans[i]` and C `main`'s from `main_at` on.
    pub(super) fn new(
        text: &str,
        spans: &[Range<usize>],
        main_at: usize,
        index: &FxMap<&str, usize>,
    ) -> Refs {
        let read = |at: Range<usize>| -> Vec<Named> {
            let base = at.start;
            (named(&text[at], index))
                .map(|r| Named {
                    at: base + r.at.start..base + r.at.end,
                    ..r
                })
                .collect()
        };
        Refs {
            fns: spans.iter().map(|span| read(span.clone())).collect(),
            main: read(main_at..text.len()),
        }
    }
}

/// Per function of the module, the one whose definition serves for it, if it is not its own.
/// `text` holds function `i`'s definition at `spans[i]` and C `main`'s after, which name the
/// functions `refs` reads; functions `gone[i]` are left out of the module, and no other names
/// one. A function's name must be `w.` and characters `named` reads whole, else it keeps its
/// definition.
pub(super) fn equal_fns(
    names: &[&str],
    text: &str,
    spans: &[Range<usize>],
    refs: &Refs,
    gone: &[bool],
) -> Vec<Option<usize>> {
    let n = spans.len();
    let mut shared = vec![None; n];
    let mut addr = vec![false; n];
    // A function left out names nothing.
    let refs: Vec<&[Named]> = (0..n)
        .map(|i| if gone[i] { &[][..] } else { &refs.fns[i][..] })
        .chain([&refs.main[..]])
        .collect();
    for r in refs.iter().flat_map(|r| r.iter()) {
        if !text[r.at.end..].starts_with('(') {
            addr[r.func] = true;
        }
    }

    // The first grouping: equal text between the names, and the names alike (a function's or
    // its direct step's). A function left out or with a name `named` misreads is alone.
    let own = |i: usize| {
        !gone[i]
            && names[i].starts_with("w.")
            && (names[i].bytes()).all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'.')
    };
    let mut first: FxMap<(Vec<&str>, Vec<bool>), u32> = FxMap::default();
    let mut group: Vec<u32> = Vec::with_capacity(n);
    let mut alone = 0;
    for (i, span) in spans.iter().enumerate() {
        if !own(i) {
            group.push(u32::MAX - alone);
            alone += 1;
            continue;
        }
        let mut pieces = Vec::with_capacity(refs[i].len() + 1);
        let mut from = span.start;
        for r in refs[i] {
            pieces.push(&text[from..r.at.start]);
            from = r.at.end;
        }
        pieces.push(&text[from..span.end]);
        let kinds = refs[i].iter().map(|r| r.direct).collect();
        let next = u32::try_from(first.len()).expect("group count");
        group.push(*first.entry((pieces, kinds)).or_insert(next));
    }
    drop(first);
    let count = |g: &[u32]| g.iter().collect::<FxSet<_>>().len();
    let mut groups = count(&group);
    // Each round splits a group whose members name functions of different groups; a round
    // that splits none ends the walk.
    loop {
        let mut ids: FxMap<(u32, Vec<u32>), u32> = FxMap::default();
        let next: Vec<u32> = (0..n)
            .map(|i| {
                let key = (group[i], refs[i].iter().map(|r| group[r.func]).collect());
                let id = u32::try_from(ids.len()).expect("group count");
                *ids.entry(key).or_insert(id)
            })
            .collect();
        let now = ids.len();
        group = next;
        if now == groups {
            break;
        }
        groups = now;
    }
    let mut rep: FxMap<u32, usize> = FxMap::default();
    for i in (0..n).filter(|&i| own(i)) {
        let r = *rep.entry(group[i]).or_insert(i);
        if r != i && !addr[i] {
            shared[i] = Some(r);
        }
    }
    shared
}

/// Appends `text[body]` with each name of a function `shared` gives another's definition naming
/// that one; `refs` are the names `body` holds (`Refs`).
pub(super) fn push_renamed(
    out: &mut String,
    text: &str,
    body: Range<usize>,
    refs: &[Named],
    names: &[&str],
    shared: &[Option<usize>],
) {
    let mut from = body.start;
    for r in refs {
        let Some(to) = shared[r.func] else { continue };
        out.push_str(&text[from..r.at.start]);
        out.push('@');
        out.push_str(names[to]);
        if r.direct {
            out.push_str(".direct");
        }
        from = r.at.end;
    }
    out.push_str(&text[from..body.end]);
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Functions equal up to the groups of what they call share one definition, a recursion
    /// with its twin included, while one whose address is taken, one with other attributes and
    /// one calling a function of another group keep theirs; the calls name the kept ones.
    #[test]
    fn equal_functions_share_one_definition() {
        let defs = [
            (
                "w.c.1",
                "define internal i64 @w.c.1(i64 %x) {\n  ret i64 %x\n}\n",
            ),
            (
                "w.c.2",
                "define internal i64 @w.c.2(i64 %x) {\n  ret i64 %x\n}\n",
            ),
            (
                "w.a.3",
                "define internal i64 @w.a.3() {\n  %t = call i64 @w.c.1(i64 1)\n  ret i64 %t\n}\n",
            ),
            (
                "w.a.4",
                "define internal i64 @w.a.4() {\n  %t = call i64 @w.c.2(i64 1)\n  ret i64 %t\n}\n",
            ),
            (
                "w.a.5",
                "define internal i64 @w.a.5() {\n  %t = call i64 @w.c.2(i64 1)\n  ret i64 %t\n}\n",
            ),
            (
                "w.r.6",
                "define internal i64 @w.r.6() {\n  %t = call i64 @w.r.7()\n  ret i64 %t\n}\n",
            ),
            (
                "w.r.7",
                "define internal i64 @w.r.7() {\n  %t = call i64 @w.r.6()\n  ret i64 %t\n}\n",
            ),
            (
                "w.c.8",
                "define internal i64 @w.c.8(i64 %x) noinline {\n  ret i64 %x\n}\n",
            ),
            (
                "w.a.9",
                "define internal i64 @w.a.9() {\n  %t = call i64 @w.c.8(i64 1)\n  ret i64 %t\n}\n",
            ),
        ];
        let mut text = String::new();
        let mut spans = Vec::new();
        for (_, d) in defs {
            spans.push(text.len()..text.len() + d.len());
            text.push_str(d);
        }
        let main_at = text.len();
        text.push_str("define i32 @main() {\n  store ptr @w.a.5, ptr null\n  ret i32 0\n}\n");
        let names: Vec<&str> = defs.iter().map(|(n, _)| *n).collect();
        let index = (names.iter().enumerate()).map(|(i, &n)| (n, i)).collect();
        let refs = Refs::new(&text, &spans, main_at, &index);
        let shared = equal_fns(&names, &text, &spans, &refs, &[false; 9]);
        let r = |i| Some(i);
        let want = [None, r(0), None, r(2), None, None, r(5), None, None];
        assert_eq!(shared, want);
        let mut out = String::new();
        for i in [4, 5] {
            push_renamed(
                &mut out,
                &text,
                spans[i].clone(),
                &refs.fns[i],
                &names,
                &shared,
            );
        }
        assert!(
            out.contains("@w.r.6() {\n  %t = call i64 @w.r.6()"),
            "{out}"
        );
        assert!(
            out.contains("@w.a.5() {\n  %t = call i64 @w.c.1(i64 1)"),
            "{out}"
        );
        assert!(!out.contains("@w.r.7") && !out.contains("@w.c.2"), "{out}");
    }
}
