//! bench/regex's Rust side, the twin of ../../regex.weir: `<model> <n> <pattern> <haystack>` runs
//! `n` rounds of one of rebar's measurement models over one haystack, both files read before the
//! first round, and prints `count <c>`, `c` the count every round gave (../README.md).

use regex::bytes::{CaptureLocations, Regex};
use std::process::ExitCode;

/// What a round does, as rebar's models name it.
#[derive(Clone, Copy)]
enum Model {
    /// The matches of the regex in the haystack.
    Count,
    /// The sum of the matches' lengths.
    CountSpans,
    /// The lines with a match.
    Grep,
    /// The capture groups that took part in a match, over every match of every line.
    GrepCaptures,
    /// `Regex::new`, then the matches in the haystack (a few dozen bytes).
    Compile,
}

fn model(s: &str) -> Option<Model> {
    match s {
        "count" => Some(Model::Count),
        "count-spans" => Some(Model::CountSpans),
        "grep" => Some(Model::Grep),
        "grep-captures" => Some(Model::GrepCaptures),
        "compile" => Some(Model::Compile),
        _ => None,
    }
}

/// The lines of `hay` as `str::lines` splits text: without their `\n` or `\r\n`, no empty last
/// line after a final `\n`.
fn lines(hay: &[u8]) -> impl Iterator<Item = &[u8]> {
    hay.split_inclusive(|&b| b == b'\n').map(|l| {
        let l = l.strip_suffix(b"\n").unwrap_or(l);
        l.strip_suffix(b"\r").unwrap_or(l)
    })
}

fn grep_captures(re: &Regex, locs: &mut CaptureLocations, hay: &[u8]) -> usize {
    let mut c = 0;
    for line in lines(hay) {
        let (mut at, mut last_end) = (0, None);
        while at <= line.len() {
            let Some(m) = re.captures_read_at(locs, line, at) else {
                break;
            };
            // An empty match where the previous one ended is skipped, as `captures_iter` does.
            if m.is_empty() && last_end == Some(m.end()) {
                at = m.end() + 1;
                continue;
            }
            c += (0..locs.len()).filter(|&i| locs.get(i).is_some()).count();
            at = m.end();
            last_end = Some(m.end());
        }
    }
    c
}

fn fail(msg: &str) -> ExitCode {
    eprintln!("{msg}");
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [m, n, pattern, haystack] = &args[..] else {
        return fail(
            "usage: regex <count|count-spans|grep|grep-captures|compile> <n> <pattern> <haystack>",
        );
    };
    let Some(m) = model(m) else {
        return fail("unknown model");
    };
    let n: usize = match n.parse() {
        Ok(n) if n > 0 => n,
        _ => return fail("n is not a positive number"),
    };
    let Ok(pat) = std::fs::read_to_string(pattern) else {
        return fail("cannot read the pattern");
    };
    let Ok(hay) = std::fs::read(haystack) else {
        return fail("cannot read the haystack");
    };
    let Ok(re) = Regex::new(&pat) else {
        return fail("the pattern does not compile");
    };
    let mut locs = re.capture_locations();
    let mut first = 0;
    for k in 0..n {
        let c = match m {
            Model::Count => re.find_iter(&hay).count(),
            Model::CountSpans => re.find_iter(&hay).map(|m| m.len()).sum(),
            Model::Grep => lines(&hay).filter(|l| re.is_match(l)).count(),
            Model::GrepCaptures => grep_captures(&re, &mut locs, &hay),
            Model::Compile => {
                let Ok(fresh) = Regex::new(&pat) else {
                    return fail("the pattern does not compile");
                };
                fresh.find_iter(&hay).count()
            }
        };
        if k == 0 {
            first = c;
        } else if c != first {
            return fail("two rounds counted differently");
        }
    }
    println!("count {first}");
    ExitCode::SUCCESS
}
