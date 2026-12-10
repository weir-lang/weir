//! A generator draws an item's capability parameters (and `main`'s root grant) before its
//! body, so some go unused, which R-UnusedCap rejects. `drop_unused_caps` deletes each one the
//! check reports, with the argument for it at every call or `with` of its item, as the rule's
//! fix and its callers would.

use std::collections::BTreeMap;

use weir::check::Rule;
use weir::syntax::{CapArg, Child, ExprKind, ItemRef, SourceMap, Span};

use super::{caught, walk};

/// `src` without the capability parameters R-UnusedCap reports, re-checked until it reports
/// none (deleting an argument may leave the caller's capability unused in turn). A program
/// that does not parse or whose check panics is returned as it is, for the judge to report.
pub fn drop_unused_caps(mut src: String) -> String {
    for _ in 0..6 {
        let Ok(Some(next)) = caught(|| pass(&src)) else {
            return src;
        };
        src = next;
    }
    src
}

/// One round: the text with every reported parameter and its arguments deleted, or `None`
/// when nothing is reported.
fn pass(src: &str) -> Option<String> {
    let an = weir::Analysis::new("generated.w", src);
    let (Ok(prog), Ok(report)) = (an.program(), an.report()) else {
        return None;
    };
    let unused: Vec<Span> = (report.diags.iter())
        .filter(|d| d.rule == Rule::UnusedCap)
        .map(|d| d.span)
        .collect();
    if unused.is_empty() {
        return None;
    }
    let sm = an.sources();
    // Per item named, the indices of its unused parameters; the edits rewrite whole lists.
    let mut drop: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    for item in prog.items() {
        let (name, caps) = match item {
            ItemRef::Fn(f) => (f.name.as_str(), &f.caps),
            ItemRef::Handler(h) => (h.name.as_str(), &h.caps),
            _ => continue,
        };
        let gone: Vec<usize> = (caps.iter().enumerate())
            .filter(|(_, c)| unused.contains(&c.span))
            .map(|(i, _)| i)
            .collect();
        if gone.is_empty() {
            continue;
        }
        let spans: Vec<Span> = caps.iter().map(|c| c.span).collect();
        edits.extend(relist(sm, src, &spans, &gone));
        drop.insert(name, gone);
    }
    for node in walk::nodes(walk::user_bodies(prog).map(Child::Block)) {
        let Child::Expr(e) = node else { continue };
        let (name, caps): (&str, &[CapArg]) = match &e.kind {
            ExprKind::Call { callee, caps, .. } => (callee, caps),
            ExprKind::With { handler, caps, .. } => (handler, caps),
            _ => continue,
        };
        if let Some(gone) = drop.get(name) {
            let spans: Vec<Span> = caps.iter().map(|c| c.span).collect();
            let gone: Vec<usize> = gone.iter().copied().filter(|&i| i < spans.len()).collect();
            edits.extend(relist(sm, src, &spans, &gone));
        }
    }
    edits.sort_by_key(|e| std::cmp::Reverse(e.0));
    let mut out = src.to_string();
    for (lo, hi, text) in edits {
        out.replace_range(lo..hi, &text);
    }
    (out != src).then_some(out)
}

/// The edit rewriting the bracketed list whose elements are at `spans` without those at `gone`:
/// the brackets go too when nothing is left. `None` when the list is not bracketed as written.
fn relist(
    sm: &SourceMap,
    src: &str,
    spans: &[Span],
    gone: &[usize],
) -> Option<(usize, usize, String)> {
    let (first, last) = (spans.first()?, spans.last()?);
    let lo = src[..sm.offset(*first) as usize]
        .trim_end()
        .len()
        .checked_sub(1)?;
    let end = sm.offset(*last) as usize + sm.slice(*last)?.len();
    let hi = end + (src[end..].len() - src[end..].trim_start().len()) + 1;
    if src.get(lo..lo + 1) != Some("[") || src.get(hi - 1..hi) != Some("]") {
        return None;
    }
    let kept: Vec<&str> = (spans.iter().enumerate())
        .filter(|(i, _)| !gone.contains(i))
        .map(|(_, s)| sm.slice(*s))
        .collect::<Option<_>>()?;
    let text = match kept.is_empty() {
        true => String::new(),
        false => format!("[{}]", kept.join(", ")),
    };
    Some((lo, hi, text))
}
