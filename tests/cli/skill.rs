//! What the skill `skills/weir` promises a reader who has the binary alone: every command, option
//! and std item its pages name exists, their programs check with no warning, print what they show
//! and pass their tests, and SKILL.md stays short enough to be read whole (tests/fmt.rs has the
//! programs' layout). And the lookup it sends that reader to, `weir doc <name>` and `weir doc
//! --search`.

use std::path::Path;

use super::{ROOT, common};
use common::SKILL_PAGES;
use weir::doc::lookup::{Query, answer};

fn page(path: &str) -> String {
    std::fs::read_to_string(Path::new(ROOT).join(path)).unwrap_or_else(|e| panic!("{path}: {e}"))
}

/// The programs of the skill's pages, each with where it opens, then what the pages write between
/// backticks outside them.
fn programs_and_spans() -> (Vec<(String, String)>, Vec<String>) {
    let (mut programs, mut spans) = (Vec::new(), Vec::new());
    for path in SKILL_PAGES {
        let text = page(path);
        let lines: Vec<&str> = text.lines().collect();
        let mut i = 0;
        while i < lines.len() {
            match common::fence(&lines, i) {
                Some((_, program, end)) => {
                    programs.push((format!("{path}:{}", i + 1), program + "\n"));
                    i = end;
                }
                None => {
                    spans.extend(lines[i].split('`').skip(1).step_by(2).map(str::to_string));
                    i += 1;
                }
            }
        }
    }
    (programs, spans)
}

/// It is loaded whole each time it is used: under 500 lines, and near 5,000 tokens at the 3.5
/// bytes a token its text takes. The front matter is what the Agent Skills format takes, and it
/// links each of its other pages.
#[test]
fn skill_is_short_and_well_formed() {
    let text = page(SKILL_PAGES[0]);
    let (front, body) = (text.strip_prefix("---\n"))
        .and_then(|t| t.split_once("\n---\n"))
        .expect("front matter");
    assert!(front.starts_with("name: weir\ndescription: "), "{front}");
    let description = (front
        .split_once("description: >-\n")
        .expect("a description")
        .1)
        .lines()
        .take_while(|l| l.starts_with(' '))
        .map(str::trim)
        .collect::<Vec<_>>()
        .join(" ");
    assert!(description.len() <= 1024, "{}", description.len());
    assert!(
        body.lines().count() < 500 && body.len() < 18_000,
        "{}",
        body.len()
    );
    for other in &SKILL_PAGES[1..] {
        let name = other
            .strip_prefix("skills/weir/")
            .expect("a page beside it");
        assert!(body.contains(&format!("({name})")), "{name}");
    }
}

/// Each std path it writes, a `{…}` list of names expanded, is an item or a module of std.
#[test]
fn skill_names_std_items_that_exist() {
    let (_, spans) = programs_and_spans();
    let mut paths = Vec::new();
    for span in spans.iter().filter(|s| s.starts_with("std::")) {
        match span.split_once("::{") {
            Some((module, names)) => paths.extend(
                (names.trim_end_matches('}').split(", ")).map(|n| format!("{module}::{n}")),
            ),
            None => paths.push(span.split('(').next().unwrap_or(span).to_string()),
        }
    }
    assert!(paths.len() >= 40, "{paths:?}");
    let missing: Vec<String> = (paths.into_iter())
        .filter_map(|p| answer(&Query::Name(p)).err())
        .collect();
    assert!(missing.is_empty(), "{}", missing.join("\n"));
}
