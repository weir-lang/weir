//! A path through a program's choices, the crate's one name for it: `weir explore` prints it,
//! `weir run --coins` and `weir test --coins` parse it, the interpreter and a native binary
//! replay it, and the conformance walk reports it.

use std::fmt;

/// A path as `weir explore` prints it after `coin:` and `weir run --coins` reads it: the answers
/// of `coin()`, `choice(n)` and the scheduler's choices (`coins`), those of the pause points of a
/// searched world's tasks (`pauses`, systems.md §21.17), and those of the weak-memory choices
/// (`weak`, core.md §4 *Weak memory*), three index spaces, each answered by its own index, so a
/// path that pauses no task and reads every latest store names the same `coins` as a run that met
/// no such point, and a native binary, which meets none, replays it. Written as the 0-based
/// indices of the `true` answers of `coins`, then of `pauses` each after a `p`, then of `weak`
/// each after a `w` (`7,13,p2,w0`), increasing within each space and comma-separated, or
/// `(none)` when there is none. Every other answer, and every one past the last index, is
/// `false`, so the indices are the whole path; they are the `choice #N` (`#pN`, `#wN`) of
/// `--trace-steps` and the `#N` (`#pN`, `#wN`) of `--explain-path`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct CoinPath {
    pub coins: Vec<bool>,
    pub pauses: Vec<bool>,
    pub weak: Vec<bool>,
}

/// The index space of a choice's answer (`CoinPath`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Space {
    Coins,
    Pauses,
    Weak,
}

impl Space {
    /// What its indices are written after.
    pub fn prefix(self) -> &'static str {
        match self {
            Space::Coins => "",
            Space::Pauses => "p",
            Space::Weak => "w",
        }
    }
}

impl fmt::Display for CoinPath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let trues = |a: &[bool]| -> Vec<usize> {
            (a.iter().enumerate())
                .filter_map(|(i, &c)| c.then_some(i))
                .collect()
        };
        let items = (trues(&self.coins).into_iter().map(|i| i.to_string()))
            .chain(trues(&self.pauses).into_iter().map(|i| format!("p{i}")))
            .chain(trues(&self.weak).into_iter().map(|i| format!("w{i}")))
            .collect::<Vec<_>>();
        match items.is_empty() {
            true => f.write_str("(none)"),
            false => f.write_str(&items.join(",")),
        }
    }
}

impl CoinPath {
    /// A path of `coins` alone, as a run that meets no pause or weak-memory point answers.
    pub fn of_coins(coins: Vec<bool>) -> CoinPath {
        CoinPath {
            coins,
            ..CoinPath::default()
        }
    }

    /// The path of a run that answered `made`, in order, the answers at the increasing indices
    /// `paused` of it its pause points', those at `weakly` its weak-memory choices'.
    pub fn of(made: &[bool], paused: &[usize], weakly: &[usize]) -> CoinPath {
        let mut path = CoinPath::default();
        let mut paused = paused.iter().peekable();
        let mut weakly = weakly.iter().peekable();
        for (i, &b) in made.iter().enumerate() {
            if paused.next_if_eq(&&i).is_some() {
                path.pauses.push(b);
            } else if weakly.next_if_eq(&&i).is_some() {
                path.weak.push(b);
            } else {
                path.coins.push(b);
            }
        }
        path
    }

    /// The answers of space `s`.
    pub fn answers(&self, s: Space) -> &[bool] {
        match s {
            Space::Coins => &self.coins,
            Space::Pauses => &self.pauses,
            Space::Weak => &self.weak,
        }
    }

    /// The answers `text` names, as `Display` writes them (spaces around an item allowed),
    /// each space's up to its last `true`; `Err` names the first item that is no index above
    /// the one before it in its space.
    pub fn parse(text: &str) -> Result<CoinPath, &str> {
        let text = text.trim();
        if text.is_empty() || text == "(none)" {
            return Ok(CoinPath::default());
        }
        let (mut coins, mut pauses, mut weak): (Vec<usize>, Vec<usize>, Vec<usize>) =
            Default::default();
        for item in text.split(',').map(str::trim) {
            let (space, digits) = match (item.strip_prefix('p'), item.strip_prefix('w')) {
                (Some(d), _) => (&mut pauses, d),
                (_, Some(d)) => (&mut weak, d),
                _ => (&mut coins, item),
            };
            let ok = !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit());
            let i = (ok.then(|| digits.parse::<u32>().ok()).flatten())
                .map(|i| i as usize)
                .filter(|&i| space.last().is_none_or(|&last| i > last))
                .ok_or(item)?;
            space.push(i);
        }
        Ok(CoinPath {
            coins: answers(&coins),
            pauses: answers(&pauses),
            weak: answers(&weak),
        })
    }
}

/// The answers whose `true`s are at the increasing indices `trues`, up to the last.
fn answers(trues: &[usize]) -> Vec<bool> {
    // Zeroed in one allocation, so a far index costs address space, not writes.
    let mut path = vec![false; trues.last().map_or(0, |&last| last + 1)];
    trues.iter().for_each(|&i| path[i] = true);
    path
}
