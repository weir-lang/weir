//! `bound` against a trivial reference: on small generated call graphs (cycles, self-calls,
//! lowering's own marks and the user's among them), each recursion is found by brute-force
//! reachability, each expansion recomputed by plain recursion with no memo, every demotion
//! replayed, and the number of demotions compared with the fewest that would do, found by
//! trying every set of marks.

use super::{Budget, Demotion, Mark, Unit, Why, bound};

/// SplitMix64: deterministic from its seed.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// No program-wide bound.
const UNBOUNDED: u64 = u64::MAX;

/// Whether `to` is reached from `from` by calls to marked units, in one call or more.
fn reaches(units: &[Unit], from: usize, to: usize) -> bool {
    let mut seen = vec![false; units.len()];
    let mut todo = vec![from];
    while let Some(f) = todo.pop() {
        for &(g, _) in &units[f].calls {
            if units[g].mark == Mark::Call || seen[g] {
                continue;
            }
            if g == to {
                return true;
            }
            seen[g] = true;
            todo.push(g);
        }
    }
    false
}

/// Whether `f` and `g` are one unit or in one recursion: each reaches the other.
fn recursion(units: &[Unit], f: usize, g: usize) -> bool {
    f == g || (reaches(units, f, g) && reaches(units, g, f))
}

/// The `User` units in a recursion with another unit: those the rule demotes first.
fn forced(units: &[Unit]) -> Vec<usize> {
    (0..units.len())
        .filter(|&u| units[u].mark == Mark::User)
        .filter(|&u| (0..units.len()).any(|g| g != u && recursion(units, u, g)))
        .collect()
}

/// `f`'s expansion by the definition, recursively: its size, and at each call of an inlined
/// unit not in a recursion with it, that unit's expansion.
fn expansion(units: &[Unit], inlined: &dyn Fn(usize) -> bool, f: usize) -> u64 {
    let mut x = units[f].size;
    for &(g, n) in &units[f].calls {
        if inlined(g) && !recursion(units, f, g) {
            x += n * expansion(units, inlined, g);
        }
    }
    x
}

/// What the user's marks add to `f` with the units of `demoted` demoted.
fn growth(units: &[Unit], demoted: &[usize], f: usize) -> u64 {
    let full = |g: usize| units[g].mark != Mark::Call && !demoted.contains(&g);
    let lowering = |g: usize| units[g].mark == Mark::Lowering;
    expansion(units, &full, f) - expansion(units, &lowering, f)
}

/// What the user's marks add over the program: over each unit not inlined.
fn program(units: &[Unit], demoted: &[usize]) -> u64 {
    (0..units.len())
        .filter(|&f| units[f].mark == Mark::Call || demoted.contains(&f))
        .map(|f| growth(units, demoted, f))
        .sum()
}

/// Whether every unit is within `budget` with `demoted` demoted.
fn within(units: &[Unit], demoted: &[usize], budget: u64) -> bool {
    (0..units.len()).all(|f| growth(units, demoted, f) <= budget)
}

/// A graph of `n` units, each calling up to three units (itself included) at 1 to 3 sites; its
/// keys the units' numbers. The draws are round r14255's review's (`scratch/review_tests.rs`).
fn graph(rng: &mut Rng, n: usize) -> Vec<Unit> {
    (0..n)
        .map(|i| {
            let mut calls: Vec<(usize, u64)> = Vec::new();
            for _ in 0..rng.below(4) {
                let g = rng.below(n as u64) as usize;
                let k = rng.below(4);
                if k > 0 && !calls.iter().any(|&(h, _)| h == g) {
                    calls.push((g, k));
                }
            }
            let mark = match rng.below(4) {
                0 => Mark::Call,
                1 => Mark::Lowering,
                _ => Mark::User,
            };
            let size = 1 + rng.below(30);
            let key = format!("u{i}");
            Unit {
                size,
                mark,
                calls,
                key,
            }
        })
        .collect()
}

/// Checks `bound`'s answer for `units` against the reference: the recursions' `User` units are
/// demoted first and only they for that reason; each later demotion is of a `User` unit not
/// demoted before and was needed when made (its function past the function budget, or the
/// program past its own, by the numbers it reports); at the end every unit is within the
/// function budget, and the program within its own or past any one demotion's help.
fn check(units: &[Unit], budget: Budget) -> Vec<Demotion> {
    let got = bound(units, budget);
    let forced = forced(units);
    let mut demoted: Vec<usize> = Vec::new();
    for d in &got {
        assert_eq!(units[d.unit].mark, Mark::User, "{d:?} of {units:?}");
        assert!(!demoted.contains(&d.unit), "{d:?} twice in {got:?}");
        match d.why {
            Why::Recursion { through } => {
                assert!(forced.contains(&d.unit), "{d:?} of {units:?}");
                assert!(
                    through != d.unit && recursion(units, d.unit, through),
                    "{d:?}"
                );
                assert!(
                    units[d.unit].calls.iter().any(|&(g, _)| g == through),
                    "{d:?}"
                );
            }
            Why::Function { into, adds, total } => {
                assert!(forced.iter().all(|u| demoted.contains(u)), "{got:?}");
                let before = growth(units, &demoted, into);
                assert_eq!(
                    (before, true),
                    (total, total > budget.function),
                    "{d:?} of {units:?}"
                );
                let after = growth(units, &[&demoted[..], &[d.unit]].concat(), into);
                assert_eq!(before - after, adds, "{d:?} of {units:?}");
            }
            Why::Program { total, .. } => {
                assert!(within(units, &demoted, budget.function), "{got:?}");
                let before = program(units, &demoted);
                assert_eq!((before, true), (total, total > budget.program), "{d:?}");
                let after = program(units, &[&demoted[..], &[d.unit]].concat());
                assert!(after < before, "{d:?} does not help: {units:?}");
            }
        }
        demoted.push(d.unit);
    }
    assert!(
        forced.iter().all(|u| demoted.contains(u)),
        "{got:?} of {units:?}"
    );
    assert!(
        within(units, &demoted, budget.function),
        "{got:?} of {units:?}"
    );
    let total = program(units, &demoted);
    let stuck = (0..units.len())
        .filter(|&u| units[u].mark == Mark::User && !demoted.contains(&u))
        .all(|u| program(units, &[&demoted[..], &[u]].concat()) >= total);
    assert!(total <= budget.program || stuck, "{got:?} of {units:?}");
    got
}

/// The fewest `User` marks to demote, the recursions' included, for every unit to be within
/// `budget`, by trying every set.
fn fewest(units: &[Unit], budget: u64) -> usize {
    let forced = forced(units);
    let free: Vec<usize> = (0..units.len())
        .filter(|&u| units[u].mark == Mark::User && !forced.contains(&u))
        .collect();
    (0u32..1 << free.len())
        .filter_map(|mask| {
            let mut set = forced.clone();
            set.extend(
                (0..free.len())
                    .filter(|i| mask >> i & 1 == 1)
                    .map(|i| free[i]),
            );
            within(units, &set, budget).then_some(set.len())
        })
        .min()
        .expect("demoting every mark is within any budget")
}

/// The answer agrees with the reference on 20,000 graphs of 1 to 8 units under function budgets
/// below 200 and no program bound, and demotes at most one mark more than the fewest that would
/// do: 63 of the 9,298 demoting graphs demote one more, none more (round r14255's review counted
/// 172 of 6,110 demoting graphs past the fewest, 177 marks, under the first rule, the largest
/// addition's path); then 4,000 more under a program bound as well.
#[test]
fn bound_agrees_with_the_reference() {
    let mut rng = Rng(777);
    let (mut demoting, mut more, mut extra) = (0, 0, 0);
    for _ in 0..20_000 {
        let n = 1 + rng.below(8) as usize;
        let units = graph(&mut rng, n);
        let function = rng.below(200);
        let got = check(
            &units,
            Budget {
                function,
                program: UNBOUNDED,
            },
        );
        if got.is_empty() {
            continue;
        }
        demoting += 1;
        let least = fewest(&units, function);
        assert!(got.len() <= least + 1, "{got:?}, fewest {least}: {units:?}");
        if got.len() > least {
            more += 1;
            extra += got.len() - least;
        }
    }
    eprintln!(
        "{demoting} of 20000 graphs demote; {more} demote more than the fewest ({extra} marks)"
    );
    assert!(demoting > 4_000, "{demoting} of 20000 graphs demote");
    for _ in 0..4_000 {
        let n = 1 + rng.below(8) as usize;
        let units = graph(&mut rng, n);
        let function = rng.below(400);
        let program = rng.below(600);
        check(&units, Budget { function, program });
    }
}

/// The same graph with its units renumbered (their keys moving with them) demotes the same
/// marks: the answer does not depend on lowering's numbering.
#[test]
fn bound_ignores_numbering() {
    let mut rng = Rng(4242);
    for _ in 0..20_000 {
        let n = 1 + rng.below(8) as usize;
        let units = graph(&mut rng, n);
        let budget = Budget {
            function: rng.below(200),
            program: if rng.below(2) == 0 {
                UNBOUNDED
            } else {
                rng.below(400)
            },
        };
        let mut perm: Vec<usize> = (0..n).collect();
        for i in (1..n).rev() {
            let j = rng.below(i as u64 + 1) as usize;
            perm.swap(i, j);
        }
        let mut moved: Vec<Unit> = units.clone();
        for (i, u) in units.iter().enumerate() {
            moved[perm[i]] = Unit {
                calls: u.calls.iter().map(|&(g, k)| (perm[g], k)).collect(),
                ..u.clone()
            };
        }
        let keys = |us: &[Unit], ds: Vec<Demotion>| -> Vec<String> {
            ds.iter().map(|d| us[d.unit].key.clone()).collect()
        };
        assert_eq!(
            keys(&units, bound(&units, budget)),
            keys(&moved, bound(&moved, budget)),
            "{units:?} renumbered {perm:?}"
        );
    }
}

/// `n` units: unit `i` calls `calls[i]` (callee, sites), each of size 10 and the user's
/// `always` but those `plain` lists.
fn units(calls: &[&[(usize, u64)]], plain: &[usize]) -> Vec<Unit> {
    (calls.iter().enumerate())
        .map(|(i, c)| Unit {
            size: 10,
            mark: if plain.contains(&i) {
                Mark::Call
            } else {
                Mark::User
            },
            calls: c.to_vec(),
            key: format!("u{i:02}"),
        })
        .collect()
}

/// The review's generator: `h_i` calls `h_{i+1}` at two sites, every `h` `always`, and `main`
/// calls `h0` once. Unbounded, `h0` would hold `2^d` copies of the leaf; bounded, a demotion
/// falls every few levels and the user's marks add at most the budget anywhere.
#[test]
fn a_doubling_chain_is_cut_every_few_levels() {
    let d = 24;
    let mut calls: Vec<Vec<(usize, u64)>> = (0..d).map(|i| vec![(i + 1, 2)]).collect();
    calls[d - 1].clear();
    calls.push(vec![(0, 1)]);
    let calls: Vec<&[(usize, u64)]> = calls.iter().map(Vec::as_slice).collect();
    let units = units(&calls, &[d]);
    let got = check(
        &units,
        Budget {
            function: 1000,
            program: UNBOUNDED,
        },
    );
    // A run of k levels holds 10 · (2^k − 1) statements, and the level above it adds twice
    // that: within 1000 for k ≤ 5, so the sixth level from each cut is demoted.
    let demoted: Vec<usize> = got.iter().map(|d| d.unit).collect();
    assert_eq!(demoted, [18, 12, 6], "{got:?}");
    let unbounded = Budget {
        function: UNBOUNDED,
        program: UNBOUNDED,
    };
    assert!(bound(&units, unbounded).is_empty());
}

/// A ring of `always` units, however small, is demoted whole, each naming the unit it calls; a
/// unit calling only itself keeps its mark (LLVM never inlines a function into itself).
#[test]
fn a_recursion_is_demoted_whole() {
    let units = units(
        &[
            &[(1, 6)],
            &[(2, 6)],
            &[(0, 6)],
            &[(3, 2)],
            &[(0, 1), (3, 1)],
        ],
        &[4],
    );
    let got = check(
        &units,
        Budget {
            function: UNBOUNDED,
            program: UNBOUNDED,
        },
    );
    let want: Vec<Demotion> = [(0, 1), (1, 2), (2, 0)]
        .map(|(unit, through)| Demotion {
            unit,
            why: Why::Recursion { through },
        })
        .to_vec();
    assert_eq!(got, want);
}

/// One `always` leaf under a hundred `always` mids, each calling it ten times, and a root
/// calling each mid: demoting the leaf alone brings the root within the budget, where the
/// largest-addition rule demoted 91 mids (round r14255's review, P2-2).
#[test]
fn a_shared_leaf_is_demoted_before_its_callers() {
    let mut calls: Vec<Vec<(usize, u64)>> = vec![Vec::new()];
    calls.extend((0..100).map(|_| vec![(0, 10)]));
    calls.push((1..=100).map(|m| (m, 1)).collect());
    let calls: Vec<&[(usize, u64)]> = calls.iter().map(Vec::as_slice).collect();
    let units = units(&calls, &[101]);
    let got = check(
        &units,
        Budget {
            function: 4096,
            program: UNBOUNDED,
        },
    );
    assert_eq!(
        got.iter().map(|d| d.unit).collect::<Vec<_>>(),
        [0],
        "{got:?}"
    );
}

/// One `always` unit called from many units, each within the function budget, past the program
/// budget together: demoted once, for the program.
#[test]
fn many_callers_are_bounded_over_the_program() {
    let mut calls: Vec<Vec<(usize, u64)>> = vec![Vec::new()];
    calls.extend((0..300).map(|_| vec![(0, 1)]));
    let calls: Vec<&[(usize, u64)]> = calls.iter().map(Vec::as_slice).collect();
    let plain: Vec<usize> = (1..=300).collect();
    let units = units(&calls, &plain);
    let got = check(
        &units,
        Budget {
            function: 4096,
            program: 1000,
        },
    );
    assert_eq!(
        got,
        [Demotion {
            unit: 0,
            why: Why::Program {
                adds: 3000,
                total: 3000
            }
        }]
    );
}

/// No user mark, no analysis: lowering's own marks are never demoted, however large.
#[test]
fn lowering_marks_alone_are_kept() {
    let units = vec![
        Unit {
            size: 1 << 20,
            mark: Mark::Lowering,
            calls: Vec::new(),
            key: "a".into(),
        },
        Unit {
            size: 1,
            mark: Mark::Call,
            calls: vec![(0, 1000)],
            key: "b".into(),
        },
    ];
    assert!(
        bound(
            &units,
            Budget {
                function: 0,
                program: 0
            }
        )
        .is_empty()
    );
}
