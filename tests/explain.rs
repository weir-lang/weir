//! `weir::Analysis::explain` is observation-only: installing its probe never changes what the
//! checker reports, on any corpus case and any line. And `weir explain`'s examples, as the
//! binary embeds them, are true: each program is rejected with exactly the diagnostics shown.
//! Tier: `check` (the first test checks every corpus case several times over).

mod common;

use weir::Analysis;
use weir::syntax::FileId;

#[test]
fn explain_is_observation_only() {
    let cases = common::programs();
    assert!(!cases.is_empty(), "no corpus cases found");
    let failures: Vec<String> =
        common::par_map(&cases, |common::CorpusProgram { name, src, .. }| {
            let an = Analysis::new(name, src);
            let sm = an.sources();
            let want = &an.report().expect("corpus case parses").diags;
            let n = src.lines().count() as u32;
            let mut lines: Vec<u32> = (1..=n).step_by(7).collect();
            lines.extend(common::error_anns(src).map(|a| a.line));
            lines.sort_unstable();
            lines.dedup();
            let mut bad = Vec::new();
            for line in lines {
                let e = an.explain(line).expect("parsed");
                if e.diags() != want.as_slice() {
                    bad.push(format!(
                        "{name}: explaining line {line} changed the diagnostics"
                    ));
                }
                // Every diagnostic on the line shows up with the context that emitted it.
                let text = e.to_string();
                for d in (want.iter())
                    .filter(|d| d.span.file == FileId::USER && sm.loc(d.span).line == line)
                {
                    if !text.contains(&format!("error[{}]", d.rule)) {
                        bad.push(format!(
                            "{name}: explaining line {line} omits {}",
                            sm.show(d)
                        ));
                    }
                }
            }
            bad
        })
        .into_iter()
        .flatten()
        .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// Every example `weir explain` can print (`weir::rules::examples`, the embedded
/// docs/rule-examples.md) belongs to a stated rule, and `weir check` on its program saved as
/// `example.weir` exits 1 printing exactly its diagnostics, each error the rule's.
#[test]
fn every_embedded_example_is_rejected_as_printed() {
    let examples: Vec<weir::rules::Example> = weir::rules::examples().collect();
    assert!(!examples.is_empty(), "no embedded examples");
    let failures: Vec<String> = common::par_map(&examples, |e| {
        if weir::rules::statement(e.rule).is_none() {
            return Some(format!("{}: an example of no stated rule", e.rule));
        }
        let printed = common::check_printed(weir::rules::EXAMPLE_FILE, &format!("{}\n", e.program));
        let own = format!("error[{}]: ", e.rule);
        let errors = || e.diagnostics.lines().filter(|l| l.starts_with("error["));
        let alone = errors().count() > 0 && errors().all(|l| l.starts_with(&own));
        // The example's block holds the diagnostics without the blank line each ends with.
        let same = printed.exit.code() == 1 && printed.text == format!("{}\n\n", e.diagnostics);
        (!alone || !same).then(|| {
            format!(
                "{}: `weir check` exits {} printing\n{}not the example's\n{}",
                e.rule,
                printed.exit.code(),
                printed.text,
                e.diagnostics
            )
        })
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
