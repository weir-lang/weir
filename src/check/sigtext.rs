//! Signatures and summaries as interface text: a function's header, a summary fact over its
//! capability parameters, its `aborts`. Above `eff` and `index`, whose values it prints; the
//! line vocabulary it prints with is `ifacetext`'s.

use super::ifacetext::*;
use super::*;

/// Summary fact `f` over capability parameters `caps` (`param_fact`): the components of the
/// supplied capabilities it holds by, any one of which suffices; `no` when it never holds.
pub(super) fn fact(f: &Fact, caps: &[CapParam]) -> String {
    render_fact(f, &|i| nth(caps.get(i).map(|c| c.name.as_str()), i), None)
}

/// A summary's `aborts` facts over capability parameters `caps`: `c.op` for each op the body
/// may abort through, `c.*` for any. An op's cause is the narrowing that removes the abort,
/// `kind_without` the bound's kind and `A` (`abort_cause`); one recorded at another kind (an
/// abort a callee of another bound passed on) adds `wider than k`.
pub(super) fn aborts(s: &InstSummary, caps: &[CapParam]) -> Vec<String> {
    let name = |i: &usize| nth(caps.get(*i).map(|c| c.name.as_str()), *i);
    (s.aborts.iter())
        .flat_map(|(i, f)| match s.abort_ops(*i) {
            Some(_) => (f.iter())
                .filter_map(|c| match c {
                    Cause::Cap(_, Narrowing::Kind(op, k)) => {
                        Some(match abort_cause(s.bounds.get(*i), op) == Some(*k) {
                            true => format!("{}.{op}", name(i)),
                            false => format!("{}.{op} wider than {k}", name(i)),
                        })
                    }
                    _ => None,
                })
                .collect(),
            None => vec![format!("{}.*", name(i))],
        })
        .collect()
}

/// A summary's `pauses` over capability parameters `caps`: `c.op` for each op the body may
/// pause through.
pub(super) fn pauses(s: &InstSummary, caps: &[CapParam]) -> Vec<String> {
    let name = |i: &usize| nth(caps.get(*i).map(|c| c.name.as_str()), *i);
    (s.pauses.iter())
        .flat_map(|(i, ops)| ops.iter().map(move |op| format!("{}.{op}", name(i))))
        .collect()
}

/// The narrowing that removes an abort through `op` of a capability bounded by `b`: its
/// kind under `b` without the `A` edge (`CapInfo::kind_cause`).
pub(super) fn abort_cause(b: Option<&CapBound>, op: &str) -> Option<Kind> {
    (b?.assumed().kinds.get(op)).and_then(|&k| kind_without(k, ONLY_A))
}

/// `fact` with capability index `i` named `name(i)`; `iface` names the resume-envelope and
/// answer-bound components a cause stands for (a handler's facts), else they read `always`.
pub(super) fn render_fact(
    f: &Fact,
    name: &dyn Fn(usize) -> String,
    iface: Option<&dyn Fn(IfaceStep) -> String>,
) -> String {
    if f.is_empty() {
        return "no".into();
    }
    // A cause no component stands for holds always, whatever the others.
    let parts: Option<BTreeSet<String>> = (f.iter())
        .map(|c| {
            Some(match c {
                Cause::Iface(s) => iface?(*s),
                Cause::Fixed => return None,
                Cause::Cap(i, Narrowing::Kind(op, k)) => {
                    format!("{}.{op} wider than {k}", name(*i))
                }
                Cause::Cap(i, Narrowing::Attr(a)) => format!("{} not {}", name(*i), a.keyword()),
                Cause::Cap(i, Narrowing::Row(r)) => {
                    format!("{} row wider than {}", name(*i), row(r))
                }
                Cause::Cap(i, Narrowing::Inside(x)) => {
                    format!("{} not inside({x})", name(*i))
                }
                Cause::Moves(i, v) => match v {
                    Via::Resume => format!("{} resumes elsewhere", name(*i)),
                    Via::HoldsArgs(op) => {
                        format!("{}.{op} holds its arguments across a migration", name(*i))
                    }
                    Via::PinsArgs(op) => format!("{}.{op} pins its callback argument", name(*i)),
                    Via::AbortsArgs(op) => {
                        format!("{}.{op} moves its callback argument's abort", name(*i))
                    }
                },
            })
        })
        .collect();
    match parts {
        Some(parts) => join(parts, " | "),
        None => "always".into(),
    }
}

/// A function's interface header: its signature as Core W writes it without the capability
/// bounds, its limit expanded (`within ground {halt} edges {A}`, which callers' capabilities
/// must fit, R-BoundSupply), `requires` and `ensures`, each `const` of a fact written as its value
/// (decision 11912): a dependent's parse of the header knows no `const`.
pub fn fn_header(f: &FnDecl, idx: &Index<'_>) -> String {
    let ps = list((f.params.iter()).map(|p| format!("{}: {}", p.name, print::param_ty(p))));
    let mut header = format!(
        "{}{}{}fn {}{}{}({ps}) -> ",
        if f.public { "pub " } else { "" },
        f.evaluable.prefix(),
        if f.is_unsafe { "unsafe " } else { "" },
        f.name,
        print::tparams(&f.tparams),
        cap_list(&f.caps),
    );
    // The limit expanded, so narrowing a `pub limit` changes the header (R-Interface).
    let limit = idx.fn_bound(&f.name).filter(|_| f.limit.is_some());
    header.push_str(&print::ret_with_limit(&f.ret, limit.as_ref()).to_string());
    let reqs: Vec<String> = (f.requires.iter())
        .map(|r| print::require_text(&r.folded()))
        .collect();
    let ens: Vec<String> = (f.ensures.iter())
        .map(|e| {
            print::ensure_text(&Ensure {
                guard: e.guard.clone(),
                fact: e.fact.folded(),
            })
        })
        .collect();
    for (kw, rs) in [("requires", reqs), ("ensures", ens)] {
        if !rs.is_empty() {
            header.push_str(&format!(" {kw} {}", list(rs)));
        }
    }
    header
}

/// `[c: E, …]`, empty for none: the capability parameters without their bounds, which are
/// lines of the interface.
pub(super) fn cap_list(cs: &[CapParam]) -> String {
    match cs {
        [] => String::new(),
        _ => format!(
            "[{}]",
            list(cs.iter().map(|c| {
                let reserve = if c.reserve { "reserve " } else { "" };
                format!("{reserve}{}: {}", c.name, cap_eff(c))
            }))
        ),
    }
}

/// A capability parameter's effect as interfaces print it: `E<τ̄>`, then `[r]` for the region
/// it serves when written.
pub(super) fn cap_eff(c: &CapParam) -> String {
    let args: Vec<Ty> = c.effect_args.iter().map(|(t, _)| t.clone()).collect();
    let mut out = fmt_effect(&c.effect, &args);
    if let Some(r) = &c.region {
        out.push_str(&format!("[{r}]"));
    }
    out
}
