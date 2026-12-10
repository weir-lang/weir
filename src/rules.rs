//! `weir explain <rule>`: the statement of a rule a diagnostic names, cut from the normative
//! text the binary embeds, so what explains a rule is the rule. `R-` and `W-` rules are stated
//! in docs/core.md §1–§4 (a `**Name.**` paragraph, its numbered clauses, a `Sources:` line, or
//! a clause another rule names `**Name:**`; the format `tests/spec.rs` holds that file to);
//! `S-` rules are the rows of docs/surface.md §12. After the statement comes the rule's example,
//! when it has one: a section of docs/rule-examples.md, embedded too, which `tests/spec.rs`
//! generates from the smallest surface reject case of each rule.

const CORE: &str = include_str!("../docs/core.md");
const SURFACE: &str = include_str!("../docs/surface.md");
const EXAMPLES: &str = include_str!("../docs/rule-examples.md");

/// The file an example's diagnostics name: its program saved under this name prints them.
pub const EXAMPLE_FILE: &str = "example.weir";

/// A stated rule: its name and its text as the document writes it (Markdown).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Statement {
    pub name: &'static str,
    /// The sentence that states the rule, or what a surface rule is reported for.
    pub summary: &'static str,
    /// What follows the summary of a rule with a paragraph of its own: its clauses, a
    /// `*Reported as*` line, `Sources:`. Empty for any other.
    pub clauses: &'static str,
    pub place: Place,
}

/// Where a rule is stated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
    /// In a paragraph of its own in docs/core.md.
    Core,
    /// As a named clause of that docs/core.md rule.
    Clause(&'static str),
    /// As a row of docs/surface.md §12.
    Surface,
}

/// `Name. summary`, the clauses, then where the rule is stated.
impl std::fmt::Display for Statement {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let Statement {
            name,
            summary,
            clauses,
            place,
        } = self;
        match place {
            Place::Surface => writeln!(f, "{name}. Reported for: {summary}\n")?,
            _ if clauses.is_empty() => writeln!(f, "{name}. {summary}\n")?,
            _ => writeln!(f, "{name}. {summary}\n{clauses}\n")?,
        }
        match place {
            Place::Core => writeln!(f, "Stated in docs/core.md §3."),
            Place::Clause(of) => writeln!(
                f,
                "Stated in docs/core.md §3, as a clause of {of}: weir explain {of}"
            ),
            Place::Surface => writeln!(f, "Stated in docs/surface.md §12."),
        }
    }
}

/// `text` split after its leading rule name, one opening with a prefix of `kinds`.
fn named(text: &'static str, kinds: &[&str]) -> Option<(&'static str, &'static str)> {
    if !kinds.iter().any(|k| text.starts_with(k)) {
        return None;
    }
    let end = text.find(|c: char| !(c.is_ascii_alphanumeric() || c == '-'))?;
    Some(text.split_at(end))
}

const CORE_KINDS: &[&str] = &["R-", "W-"];

/// The rule a core.md line opens the paragraph of, and its first sentence: `**R-Name.** …` or
/// `**R-Name (decision N).** …`.
fn opens(line: &'static str) -> Option<(&'static str, &'static str)> {
    let (name, rest) = named(line.strip_prefix("**")?, CORE_KINDS)?;
    if !rest.starts_with('.') && !rest.starts_with(" (") {
        return None;
    }
    let (_, summary) = rest.split_once("**")?;
    Some((name, summary.trim()))
}

/// The rule a numbered clause names and states: `2. **R-Name:** …`.
fn clause(line: &'static str) -> Option<(&'static str, &'static str)> {
    let (number, rest) = line.split_once(". **")?;
    if number.is_empty() || !number.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let (name, rest) = named(rest, CORE_KINDS)?;
    Some((name, rest.strip_prefix(":**")?.trim()))
}

/// Every stated rule: core.md's paragraphs in order, then its named clauses, then surface.md's
/// rows.
pub fn statements() -> impl Iterator<Item = Statement> {
    // §5 on is the corpus, the monitors and the kernel model, which cite rules in bold too.
    let stated = CORE.split("\n## 5. ").next().unwrap_or(CORE);
    let mut lines = stated.split_inclusive('\n').peekable();
    let paragraphs = std::iter::from_fn(move || {
        let (name, summary) = lines.find_map(opens)?;
        let start = lines.peek().map_or(stated.len(), |l| offset(stated, l));
        let (mut end, mut sourced) = (start, false);
        // Through its `Sources:` line, which §3's format gives every rule.
        while let Some(l) = lines.next_if(|l| opens(l).is_none() && !l.starts_with('#')) {
            end = offset(stated, l) + l.len();
            sourced = l.starts_with("Sources:");
            if sourced {
                break;
            }
        }
        // §1 states a rule inside its grammar with no such line: its text is the paragraphs
        // that open with its name.
        let own = |l: &&str| l.trim().is_empty() || l.starts_with(name);
        let clauses = match sourced {
            true => &stated[start..end],
            false => {
                let own = stated[start..end].split_inclusive('\n').take_while(own);
                &stated[start..start + own.map(str::len).sum::<usize>()]
            }
        };
        Some(Statement {
            name,
            summary,
            clauses: clauses.trim_end(),
            place: Place::Core,
        })
    });
    let mut within = None;
    let clauses = stated.lines().filter_map(move |l| {
        if let Some((rule, _)) = opens(l) {
            within = Some(rule);
        }
        let (name, summary) = clause(l)?;
        Some(Statement {
            name,
            summary,
            clauses: "",
            place: Place::Clause(within?),
        })
    });
    let surface = SURFACE.lines().filter_map(|l| {
        let (name, rest) = named(l.strip_prefix("| `")?, &["S-"])?;
        Some(Statement {
            name,
            summary: rest.strip_prefix("` | ")?.trim_end_matches(" |"),
            clauses: "",
            place: Place::Surface,
        })
    });
    paragraphs.chain(clauses).chain(surface)
}

/// Where `part`, a slice of `whole`, starts in it.
fn offset(whole: &str, part: &str) -> usize {
    part.as_ptr() as usize - whole.as_ptr() as usize
}

/// The statement of the rule a diagnostic names as `name` (`R-Loan`, `W-Move`, `S-Cap`).
pub fn statement(name: &str) -> Option<Statement> {
    statements().find(|s| s.name == name)
}

/// A surface program `weir check` rejects with `rule` alone, and what it prints for it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Example {
    pub rule: &'static str,
    /// The whole program, without its last newline.
    pub program: &'static str,
    /// What `weir check` prints for the program saved as `EXAMPLE_FILE`, likewise.
    pub diagnostics: &'static str,
}

/// The program and its diagnostics as fenced blocks, as the statement before them is Markdown.
impl std::fmt::Display for Example {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let Example {
            program,
            diagnostics,
            ..
        } = self;
        writeln!(
            f,
            "Example, saved as `{EXAMPLE_FILE}`:\n\n```weir\n{program}\n```\n"
        )?;
        writeln!(
            f,
            "`weir check {EXAMPLE_FILE}` prints:\n\n```text\n{diagnostics}\n```"
        )
    }
}

/// Every example, in docs/rule-examples.md's order: a `## <rule>` section's ```` ```weir ````
/// block and the ```` ```text ```` block after it.
pub fn examples() -> impl Iterator<Item = Example> {
    EXAMPLES.split("\n## ").skip(1).filter_map(|section| {
        let (rule, rest) = section.split_once('\n')?;
        let (_, rest) = rest.split_once("\n```weir\n")?;
        let (program, rest) = rest.split_once("\n```\n")?;
        let (_, rest) = rest.split_once("\n```text\n")?;
        let (diagnostics, _) = rest.split_once("\n```\n")?;
        Some(Example {
            rule,
            program,
            diagnostics,
        })
    })
}

/// The example of the rule a diagnostic names as `name`, if a surface program shows it alone.
pub fn example(name: &str) -> Option<Example> {
    examples().find(|e| e.rule == name)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every rule a diagnostic can carry has a statement to print, and a core rule's text is
    /// its own: it ends at its `Sources:` line, or, for one §1 states without, holds only the
    /// paragraphs that open with its name.
    #[test]
    fn every_reported_rule_is_stated() {
        let reported = (crate::check::Rule::ALL.iter().map(|r| r.name()))
            .chain(crate::surface::SRule::ALL.iter().map(|r| r.name()))
            .chain(
                crate::diagnostics::PackageRule::ALL
                    .iter()
                    .map(|r| r.name()),
            );
        for name in reported {
            let s = statement(name).unwrap_or_else(|| panic!("{name} has no statement"));
            assert!(!s.summary.is_empty(), "{name}");
            let mut lines = s.clauses.lines().filter(|l| !l.trim().is_empty());
            let last = s.clauses.lines().last().unwrap_or_default();
            assert!(
                last.starts_with("Sources:") || lines.all(|l| l.starts_with(name)),
                "{name} runs on past its text, to `{last}`"
            );
        }
        let mut names: Vec<&str> = statements().map(|s| s.name).collect();
        let stated = names.len();
        names.sort_unstable();
        names.dedup();
        assert_eq!(names.len(), stated, "a rule is stated twice");
    }

    /// An example prints its program, then its diagnostics, each fenced under the line that
    /// says what it is; every embedded example is one stated rule's own, and a rule no single
    /// file is rejected with (a package rule) has none.
    #[test]
    fn an_example_is_a_stated_rules_program_and_diagnostics() {
        let e = Example {
            rule: "R-X",
            program: "fn main() {}",
            diagnostics: "example.weir:1:1: error[R-X]: no",
        };
        assert_eq!(
            e.to_string(),
            "Example, saved as `example.weir`:\n\n```weir\nfn main() {}\n```\n\n\
             `weir check example.weir` prints:\n\n```text\nexample.weir:1:1: error[R-X]: no\n```\n"
        );
        let mut rules: Vec<&str> = examples().map(|e| e.rule).collect();
        assert_eq!(rules.len(), EXAMPLES.matches("\n## ").count());
        for e in examples() {
            assert!(statement(e.rule).is_some(), "{}", e.rule);
            assert_eq!(example(e.rule), Some(e));
            assert!(!e.program.is_empty() && !e.diagnostics.is_empty(), "{e:?}");
        }
        let embedded = rules.len();
        rules.sort_unstable();
        rules.dedup();
        assert_eq!(rules.len(), embedded, "a rule has two examples");
        assert!(rules.contains(&"R-Loan") && rules.contains(&"S-Cap") && rules.contains(&"W-Move"));
        assert_eq!(example("R-DepCycle"), None);
    }
}
