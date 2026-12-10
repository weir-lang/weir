//! R-Canon clauses 5 and 13 against a reference that unfolds resolution: random families of up
//! to four `canon` declarations over `Z`, `S<N>`, `P<A, B>`, `Wr<X>` and `Dn<X>`, of a trait `R`
//! with no output and a trait `T` with two, whose bounds' outputs determine parameters and whose
//! handlers take trait capabilities and bound their own parameters, at their own or at built
//! arguments. The checker's resolution (`canon_unresolved`) must end at every root; where it
//! resolves, the reference resolves within twice the budget, so an admitted use never runs past
//! the unfolding; and it refuses only what the reference refuses or what spends the budget.

use super::*;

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

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn pct(&mut self, pct: usize) -> bool {
        self.below(100) < pct
    }
}

/// The constructors and traits, each trait declared at `U`, a type no root names, so that both
/// are traits (R-Canon clause 2) whatever a family declares.
const SETUP: &str = "struct Z: forget {}\nstruct S<N>: forget {}\nstruct P<A, B>: forget {}\nstruct Wr<X>: forget {}\nstruct Dn<X>: forget {}\nstruct U: forget {}\neffect R<Self_> { tail op go(__self: &Self_) -> Int; }\neffect T<Self_, O, O2> { tail op go(__self: &Self_) -> Int; }\nhandler RU for R<U> { tail go(__self: &U) { 0 } }\ncanon R<U> = RU;\nhandler TU for T<U, Z, Z> { tail go(__self: &U) { 0 } }\ncanon T<U, Z, Z> = TU;\n";

/// `<ps>`, or nothing for no parameters.
fn list(ps: &[String]) -> String {
    if ps.is_empty() {
        String::new()
    } else {
        format!("<{}>", ps.join(", "))
    }
}

/// A pattern of height at most `height` over `params`, `Z` among its leaves.
fn pattern(rng: &mut Rng, params: &[String], height: usize) -> String {
    let leaf = |rng: &mut Rng| match rng.below(params.len() + 1) {
        0 => "Z".to_string(),
        i => params[i - 1].clone(),
    };
    if height == 0 || rng.pct(40) {
        return leaf(rng);
    }
    match rng.below(2) {
        0 => format!("S<{}>", pattern(rng, params, height - 1)),
        _ => format!(
            "P<{}, {}>",
            pattern(rng, params, height - 1),
            pattern(rng, params, height - 1)
        ),
    }
}

/// A `Self` pattern with head `head` (`Z`, `S` or `P`) over parameters `A` and `B`, and the
/// parameters it names.
fn this_at(rng: &mut Rng, head: usize) -> (String, Vec<String>) {
    let own: Vec<String> = ["A", "B"].iter().map(|s| s.to_string()).collect();
    let this = match head {
        0 => "Z".to_string(),
        1 => format!("S<{}>", pattern(rng, &own, 1)),
        _ => format!("P<{}, {}>", pattern(rng, &own, 1), pattern(rng, &own, 1)),
    };
    let named = own
        .into_iter()
        .filter(|p| this.contains(p.as_str()))
        .collect();
    (this, named)
}

/// Draws a declaration's `T` outputs over its parameters, or none for an `R` declaration.
type Outputs = dyn Fn(&mut Rng, &[String]) -> Option<(String, String)>;

/// A declaration matched, with what its match binds.
type Matched<'p> = Option<(&'p CanonDecl, Vec<(String, Ty)>)>;

/// Declaration `k` of `R` (`outs` none) or of `T` at `this` as Core W, its handler `H{k}`: its
/// parameters those `this` names and those its bounds' outputs determine; its handler's own
/// (each `Q`-prefixed, so a substitution by the declaration's names would show) maybe with one
/// more, `QX`, at an argument built of the declaration's, which a trait capability of `R` or `T`,
/// a `canon` bound of `R` or of `T` with arguments naming the handler's parameters, or both
/// name, and maybe a capability at one of its own. `outs` draws the `T` outputs.
fn decl(rng: &mut Rng, k: usize, this: &str, mut params: Vec<String>, outs: &Outputs) -> String {
    let mut bounds: Vec<(String, String)> = Vec::new();
    let mut fresh = ["C", "D", "E", "F", "G", "J"].into_iter().map(String::from);
    for _ in 0..rng.below(4) {
        if params.is_empty() {
            break;
        }
        // A bound on the parameter the last bound determined feeds an output to a `Self`.
        let on = match rng.pct(50) {
            true => params[params.len() - 1].clone(),
            false => params[rng.below(params.len())].clone(),
        };
        let bound = if rng.pct(45) {
            "R".to_string()
        } else {
            let f = fresh.next().expect("six names");
            let got = match rng.below(3) {
                0 => f.clone(),
                1 => format!("S<{f}>"),
                _ => format!("P<{f}, Z>"),
            };
            params.push(f);
            let second = if rng.pct(50) {
                let g = fresh.next().expect("six names");
                params.push(g.clone());
                g
            } else {
                pattern(rng, &[], 1)
            };
            format!("T<{got}, {second}>")
        };
        bounds.push((on, bound));
    }
    let with_bounds = |ps: &[String], bounds: &[(String, String)]| -> Vec<String> {
        (ps.iter())
            .map(|p| {
                let bs: Vec<&str> = (bounds.iter())
                    .filter(|(on, _)| on == p)
                    .map(|(_, b)| b.as_str())
                    .collect();
                if bs.is_empty() {
                    p.clone()
                } else {
                    format!("{p}: canon({})", bs.join(", "))
                }
            })
            .collect()
    };
    let (effect, args) = match outs(rng, &params) {
        Some((o, o2)) => ("T", format!("{this}, {o}, {o2}")),
        None => ("R", this.to_string()),
    };
    let q = |s: &str| -> String {
        let mut out = String::new();
        for (i, ch) in s.char_indices() {
            let alone = |j: Option<char>| j.is_none_or(|c| !c.is_ascii_alphanumeric());
            let word = ch.is_ascii_uppercase()
                && alone(s[..i].chars().last())
                && alone(s[i + 1..].chars().next())
                && params.iter().any(|p| p.len() == 1 && p.starts_with(ch));
            if word {
                out.push('Q');
            }
            out.push(ch);
        }
        out
    };
    let mut hparams: Vec<String> = params.iter().map(|p| q(p)).collect();
    let mut targs = params.clone();
    let mut hbounds: Vec<(String, String)> = Vec::new();
    let mut caps: Vec<String> = Vec::new();
    if rng.pct(40) {
        hparams.push("QX".into());
        targs.push(pattern(rng, &params, 2));
        let arg = |rng: &mut Rng| match hparams.len() {
            1 => "Z".to_string(),
            n => hparams[rng.below(n - 1)].clone(),
        };
        let bound = match rng.pct(60) {
            true => "R".to_string(),
            false => format!("T<{}, {}>", arg(rng), arg(rng)),
        };
        let cap = match rng.pct(60) {
            true => "e: R<QX>".to_string(),
            false => format!("e: T<QX, {}, Z>", arg(rng)),
        };
        match rng.below(3) {
            0 => caps.push(cap),
            1 => hbounds.push(("QX".into(), bound)),
            _ => {
                caps.push(cap);
                hbounds.push(("QX".into(), bound));
            }
        }
    }
    if !params.is_empty() && rng.pct(15) {
        let p = &params[rng.below(params.len())];
        caps.push(format!("f: R<{}>", q(p)));
    }
    let caps = if caps.is_empty() {
        String::new()
    } else {
        format!("[{}]", caps.join(", "))
    };
    format!(
        "handler H{k}{}{caps} for {effect}<{}> {{ tail go(__self: &{}) {{ 0 }} }}\ncanon{} {effect}<{args}> = H{k}{};\n",
        list(&with_bounds(&hparams, &hbounds)),
        q(&args),
        q(this),
        list(&with_bounds(&params, &bounds)),
        list(&targs)
    )
}

/// One random family as Core W: two to four declarations, none two of a trait at one head.
fn family(rng: &mut Rng) -> String {
    let mut out = String::from(SETUP);
    let mut heads: Vec<(bool, usize)> = Vec::new();
    for k in 0..2 + rng.below(3) {
        let with_out = rng.pct(60);
        let head = rng.below(3);
        if heads.contains(&(with_out, head)) {
            continue;
        }
        heads.push((with_out, head));
        let (this, params) = this_at(rng, head);
        let outs = move |rng: &mut Rng, ps: &[String]| {
            with_out.then(|| (pattern(rng, ps, 2), pattern(rng, ps, 1)))
        };
        out += &decl(rng, k, &this, params, &outs);
    }
    out + "fn main() -> Int { 0 }\n"
}

/// A family driven as the corpus's `Run` is: `R<Wr<X>>` steps `X` by `T` and resolves `R` at the
/// first output, `R<Dn<X>>` ends, and one to four `T` declarations hand back a `Wr` or a `Dn` of a
/// pattern over their `Self`'s parameters, so most families cycle through an output.
fn driven(rng: &mut Rng) -> String {
    let mut out = String::from(SETUP);
    out += "handler HW<X, Y, Y2> for R<Wr<X>> { tail go(__self: &Wr<X>) { 0 } }\ncanon<X: canon(T<Y, Y2>), Y: canon(R), Y2> R<Wr<X>> = HW<X, Y, Y2>;\nhandler HD<X> for R<Dn<X>> { tail go(__self: &Dn<X>) { 0 } }\ncanon<X> R<Dn<X>> = HD<X>;\n";
    let mut heads = Vec::new();
    for k in 0..1 + rng.below(4) {
        let head = rng.below(3);
        if heads.contains(&head) {
            continue;
        }
        heads.push(head);
        let (this, params) = this_at(rng, head);
        let outs = |rng: &mut Rng, ps: &[String]| {
            let wrap = if rng.pct(60) { "Wr" } else { "Dn" };
            Some((
                format!("{wrap}<{}>", pattern(rng, ps, 2)),
                pattern(rng, ps, 1),
            ))
        };
        out += &decl(rng, k, &this, params, &outs);
    }
    out + "fn main() -> Int { 0 }\n"
}

/// What the reference finds for one requirement.
#[derive(Clone, Debug, PartialEq)]
enum Outcome {
    /// Resolved, with the trait's arguments after `Self`.
    Args(Vec<Ty>),
    Fails,
    /// The unfolding spent twice the checker's budget.
    Diverges,
}

/// Binds `pat`'s parameters `params` so that it is `ty`.
fn bind(pat: &Ty, ty: &Ty, params: &[&str], sub: &mut Vec<(String, Ty)>) -> bool {
    if let Ty::Param(p) = pat
        && params.contains(&p.as_str())
    {
        return match sub.iter().find(|(n, _)| n == p) {
            Some((_, t)) => t == ty,
            None => {
                sub.push((p.clone(), ty.clone()));
                true
            }
        };
    }
    match (pat, ty) {
        (Ty::Named(a, _, xs), Ty::Named(b, _, ys)) => {
            a == b
                && xs.len() == ys.len()
                && xs.iter().zip(ys).all(|(x, y)| bind(x, y, params, sub))
        }
        _ => false,
    }
}

/// The number of type constructors in `t`.
fn size(t: &Ty) -> usize {
    1 + t.children().map(size).sum::<usize>()
}

fn names(tparams: &[TypeParam]) -> Vec<&str> {
    TypeParam::types(tparams)
        .map(|tp| tp.name.as_str())
        .collect()
}

/// The reference: resolution unfolded from one root, as clause 5 states it, spending each
/// matched `Self`'s size from twice the budget.
struct Unfold<'p> {
    prog: &'p Program,
    left: usize,
    /// The requirements being resolved, each with how it was opened (clause 5's cut).
    chain: Vec<((String, Vec<Ty>), Link)>,
    /// The `Self`s whose trait arguments are being found, and what was found.
    finding: Vec<(String, Ty)>,
    known: HashMap<(String, Ty), Option<Vec<Ty>>>,
    cuts: usize,
    /// The requirements resolved meeting no repeat, with their outputs, and the repeats met.
    resolved: HashMap<(String, Vec<Ty>), Vec<Ty>>,
    agains: usize,
}

/// The unfolding spent its bound.
struct Spent;

impl<'p> Unfold<'p> {
    fn spend(&mut self, t: &Ty) -> Result<(), Spent> {
        let n = size(t);
        if n > self.left {
            self.left = 0;
            return Err(Spent);
        }
        self.left -= n;
        Ok(())
    }

    /// The declaration of `effect` whose `Self` matches `this`, bound through its bounds'
    /// outputs (none when one contradicts what is bound).
    fn by_self(&mut self, effect: &str, this: &Ty) -> Result<Matched<'p>, Spent> {
        self.spend(this)?;
        let prog = self.prog;
        for d in prog.canons.iter().filter(|d| d.effect == effect) {
            let mut sub = Vec::new();
            if bind(&d.effect_args[0].0, this, &names(&d.tparams), &mut sub) {
                return Ok(self.determine(d, &mut sub)?.then_some((d, sub)));
            }
        }
        Ok(None)
    }

    /// Binds what `d`'s bounds' outputs determine, a bound whose trait arguments are not found
    /// leaving them unbound.
    fn determine(&mut self, d: &CanonDecl, sub: &mut Vec<(String, Ty)>) -> Result<bool, Spent> {
        let params = names(&d.tparams);
        let mut done: Vec<(usize, usize)> = Vec::new();
        loop {
            let mut progress = false;
            for (i, tp) in TypeParam::types(&d.tparams).enumerate() {
                let Some(t) = sub
                    .iter()
                    .find(|(n, _)| *n == tp.name)
                    .map(|(_, t)| t.clone())
                else {
                    continue;
                };
                for (j, c) in tp.bound.canon.iter().enumerate() {
                    if c.args.is_empty() || done.contains(&(i, j)) {
                        continue;
                    }
                    done.push((i, j));
                    progress = true;
                    let Some(full) = self.args_at(&c.effect, &t)? else {
                        continue;
                    };
                    for ((p, _), got) in c.args.iter().zip(full.iter().skip(1)) {
                        if !bind(p, got, &params, sub) {
                            return Ok(false);
                        }
                    }
                }
            }
            if !progress {
                return Ok(true);
            }
        }
    }

    /// `effect`'s arguments at `this`, as its declaration gives them; one needed again while it
    /// is found gives none, and an answer that read none is kept.
    fn args_at(&mut self, effect: &str, this: &Ty) -> Result<Option<Vec<Ty>>, Spent> {
        let key = (effect.to_string(), this.clone());
        if let Some(k) = self.known.get(&key) {
            return Ok(k.clone());
        }
        if self.finding.contains(&key) {
            self.cuts += 1;
            return Ok(None);
        }
        self.finding.push(key.clone());
        let cuts = self.cuts;
        let found = self.by_self(effect, this).map(|m| {
            m.map(|(d, sub)| {
                let outs = (d.effect_args.iter().skip(1)).map(|(a, _)| a.subst_ty(&sub));
                std::iter::once(this.clone()).chain(outs).collect()
            })
        });
        self.finding.pop();
        let found = found?;
        if self.cuts == cuts {
            self.known.insert(key, found.clone());
        }
        Ok(found)
    }

    /// Resolves `canon effect<args>`, opened by `link`: its declaration's bounds at their
    /// instances, its handler's parameters' `canon` bounds at its arguments and its handler's
    /// trait capabilities; what repeats a bound's requirement or names a parameter no bound
    /// determined is skipped. A requirement needed again fails where every link between nests
    /// it, and is met across a handler's parameter's bound; one resolved meeting no repeat
    /// resolves again for nothing.
    fn resolve(&mut self, effect: &str, args: &[Ty], link: Link) -> Outcome {
        let key = (effect.to_string(), args.to_vec());
        let mut lazy = link == Link::Lazy;
        for (k, l) in self.chain.iter().rev() {
            if *k == key {
                self.agains += 1;
                return match lazy {
                    true => Outcome::Args(args[1..].to_vec()),
                    false => Outcome::Fails,
                };
            }
            lazy |= *l == Link::Lazy;
        }
        if let Some(outs) = self.resolved.get(&key) {
            return Outcome::Args(outs.clone());
        }
        let m = match self.by_self(effect, &args[0]) {
            Ok(m) => m,
            Err(Spent) => return Outcome::Diverges,
        };
        let Some((d, mut sub)) = m else {
            return Outcome::Fails;
        };
        let params = names(&d.tparams);
        let outs_match = d.effect_args.len() == args.len()
            && (d.effect_args.iter().skip(1).zip(&args[1..]))
                .all(|((p, _), t)| bind(p, t, &params, &mut sub));
        if !outs_match {
            return Outcome::Fails;
        }
        let agains = self.agains;
        self.chain.push((key.clone(), link));
        let out = self.opened(d, &sub);
        self.chain.pop();
        match out {
            Some(o) => o,
            None => {
                let outs: Vec<Ty> = (d.effect_args.iter().skip(1))
                    .map(|(a, _)| a.subst_ty(&sub))
                    .collect();
                if self.agains == agains {
                    self.resolved.insert(key, outs.clone());
                }
                Outcome::Args(outs)
            }
        }
    }

    /// What resolving `d` at `sub` opens: `None` when all of it resolves.
    fn opened(&mut self, d: &CanonDecl, sub: &[(String, Ty)]) -> Option<Outcome> {
        let mut needed: Vec<(String, Vec<Ty>)> = Vec::new();
        for tp in TypeParam::types(&d.tparams) {
            let Some(t) = sub
                .iter()
                .find(|(n, _)| *n == tp.name)
                .map(|(_, t)| t.clone())
            else {
                continue;
            };
            let mut worst = None;
            for c in &tp.bound.canon {
                let a: Vec<Ty> = std::iter::once(t.clone())
                    .chain(c.args.iter().map(|(a, _)| a.subst_ty(sub)))
                    .collect();
                match self.resolve(&c.effect, &a, Link::Bound) {
                    Outcome::Args(_) => {}
                    Outcome::Diverges => return Some(Outcome::Diverges),
                    Outcome::Fails => worst = Some(Outcome::Fails),
                }
                needed.push((c.effect.clone(), a));
            }
            if worst.is_some() {
                return worst;
            }
        }
        let h = self.prog.handlers.iter().find(|h| h.name == d.handler)?;
        let targs: Vec<Ty> = d.targs.iter().map(|(t, _)| t.subst_ty(sub)).collect();
        let open: Vec<&str> = (names(&d.tparams).into_iter())
            .filter(|p| sub.iter().all(|(n, _)| n != p))
            .collect();
        let skip = |needed: &[(String, Vec<Ty>)], e: &str, a: &[Ty]| {
            a.iter().any(|t| open.iter().any(|p| mentions(t, p)))
                || needed.iter().any(|(n, b)| n == e && b == a)
        };
        let hsub = subst_for(&h.tparams, &targs);
        for (tp, t) in TypeParam::types(&h.tparams).zip(&targs) {
            for c in &tp.bound.canon {
                let a: Vec<Ty> = std::iter::once(t.clone())
                    .chain(c.args.iter().map(|(a, _)| a.subst_ty(&hsub)))
                    .collect();
                if skip(&needed, &c.effect, &a) {
                    continue;
                }
                match self.resolve(&c.effect, &a, Link::Lazy) {
                    Outcome::Args(_) => {}
                    other => return Some(other),
                }
            }
        }
        let hparams = names(&h.tparams);
        for c in &h.caps {
            let at_param = matches!(c.effect_args.first(), Some((Ty::Param(p), _)) if hparams.contains(&p.as_str()));
            if !at_param {
                continue;
            }
            let a: Vec<Ty> = (c.effect_args.iter())
                .map(|(t, _)| t.subst_ty(&hsub))
                .collect();
            if skip(&needed, &c.effect, &a) {
                continue;
            }
            match self.resolve(&c.effect, &a, Link::Cap) {
                Outcome::Args(_) => {}
                other => return Some(other),
            }
        }
        None
    }
}

/// Whether `why` is a requirement needed again reached, and closed, through trait capabilities
/// alone: installing it nests capabilities without end. One reached through a declaration's or
/// a handler parameter's bound is not installed by the run that resolves the first.
fn capability_cycle(why: &Unresolved<'_>) -> bool {
    match why {
        Unresolved::Again { bound } => !bound,
        Unresolved::Cap { why, .. } => capability_cycle(why),
        Unresolved::Param { .. }
        | Unresolved::Handler { .. }
        | Unresolved::Undeclared
        | Unresolved::Regions { .. }
        | Unresolved::Bound { .. }
        | Unresolved::Served { .. }
        | Unresolved::Limit { .. } => false,
    }
}

/// Family `src` with a `main` installing `canon R<root>`.
fn with_main(src: &str, root: &Ty) -> String {
    let body = src
        .trim_end()
        .strip_suffix("fn main() -> Int { 0 }")
        .expect("a family");
    format!(
        "{body}fn main() -> Int {{\n    let x = {root} {{}};\n    with h = canon R<{root}> {{ h.go(&x) }}\n}}\n"
    )
}

/// What running `with_main` gives, unchecked: the interpreter installs the declared handler and
/// nests its trait capabilities, as `weir run`.
fn installed(src: &str, root: &Ty) -> crate::interp::RunResult {
    let an = crate::Analysis::new("family.w", &with_main(src, root));
    let idx = an.unchecked_index().expect("a family parses");
    let limits = crate::interp::Limits {
        depth: 300,
        ..crate::interp::Limits::default()
    };
    crate::interp::run(&idx, limits)
}

/// Whether a run ended with a value.
fn ran(r: &crate::interp::RunResult) -> bool {
    matches!(
        r,
        crate::interp::RunResult::Outcome {
            outcome: crate::interp::Outcome::Value(_),
            ..
        }
    )
}

/// Every type of height at most two over `Z`, `S` and `P`, and each in a `Wr` and a `Dn`.
fn roots() -> Vec<Ty> {
    let named = |n: &str, args: Vec<Ty>| Ty::Named(n.into(), None, args);
    let mut level = vec![named("Z", vec![])];
    for _ in 0..2 {
        let mut next = vec![named("Z", vec![])];
        for a in &level {
            next.push(named("S", vec![a.clone()]));
            for b in &level {
                next.push(named("P", vec![a.clone(), b.clone()]));
            }
        }
        level = next;
    }
    let wrapped: Vec<Ty> = (level.iter())
        .flat_map(|t| [named("Wr", vec![t.clone()]), named("Dn", vec![t.clone()])])
        .collect();
    level.extend(wrapped);
    level
}

fn program(src: &str) -> Program {
    crate::Analysis::new("family.w", src)
        .into_program()
        .unwrap_or_else(|_| panic!("a family parses:\n{src}"))
}

/// The checker's resolution against the reference and against the interpreter, over 8000
/// random families at 39 roots each. Where the checker resolves `R` at a root, the reference
/// resolves it within twice the budget, and a `main` installing it runs to a value (the run
/// installs each trait capability nested; none admitted runs past the unfolding or fails to
/// install); where the checker refuses short of the budget, the reference refuses too; where it
/// spends the budget, the reference runs past twice it. A refusal by a cycle of trait
/// capabilities alone means a run that nests without end, so no installing run of that root, nor
/// of any root a declaration so refused serves, ends with a value; the declarations are checked
/// as `check_canon_decls` checks them, under their own requirement. Refusals the run does not
/// witness (a declaration's bound needed again or missing, decision 520; a handler's
/// parameter's bound no clause asks for; the budget) are the rules' stated exceptions.
#[test]
fn resolution_agrees_with_the_reference_unfolding_and_the_run() {
    let mut rng = Rng(11642);
    let (mut resolved, mut refused, mut spent, mut runs) = (0, 0, 0, 0);
    let (mut handler_refused, mut cycles, mut declared_cycles) = (0, 0, 0);
    for _ in 0..8000 {
        let src = if rng.pct(50) {
            driven(&mut rng)
        } else {
            family(&mut rng)
        };
        let prog = program(&src);
        let mut c = Checker::new(Index::new(&prog), None, None);
        // Each declaration's capabilities refused by a cycle of capabilities alone.
        let mut cyclic: Vec<&CanonDecl> = Vec::new();
        for d in &prog.canons {
            let Some(h) = prog.handlers.iter().find(|h| h.name == d.handler) else {
                continue;
            };
            c.scope = UnitScope {
                tparams: ScopeTParams::borrowed(&d.tparams),
                canon_decl: Some(d),
                ..UnitScope::default()
            };
            let targs: Vec<Ty> = d.targs.iter().map(|(t, _)| t.clone()).collect();
            for cc in c.idx.canon_caps(h, &targs) {
                if let CanonCap::Trait(x, args) = cc
                    && c.cap_unresolved(d, &x, &args)
                        .is_some_and(|w| capability_cycle(&w))
                {
                    cyclic.push(d);
                    declared_cycles += 1;
                }
            }
        }
        c.scope = UnitScope::default();
        let serves = |d: &CanonDecl, t: &Ty| {
            d.effect == "R" && bind(&d.effect_args[0].0, t, &names(&d.tparams), &mut Vec::new())
        };
        // A family with a capability installs nested at run time: its runs are the witnesses.
        let nests = src.contains("[e: ") || src.contains("[f: ") || src.contains(", f: ");
        let mut witnessed = 0;
        for t in roots() {
            let mut unfold = Unfold {
                prog: &prog,
                left: 2 * CANON_LIMIT,
                chain: Vec::new(),
                finding: Vec::new(),
                known: HashMap::new(),
                cuts: 0,
                resolved: HashMap::new(),
                agains: 0,
            };
            let want = unfold.resolve("R", std::slice::from_ref(&t), Link::Bound);
            let got = c.canon_unresolved("R", std::slice::from_ref(&t), AMBIENT);
            let cycle = got.as_ref().is_some_and(capability_cycle);
            let must_nest = cycle || cyclic.iter().any(|d| serves(d, &t));
            if nests && witnessed < 4 && (got.is_none() || must_nest) {
                witnessed += 1;
                runs += 1;
                let r = installed(&src, &t);
                // The whole program's check, declarations included, judges what the use alone
                // does not (a capability of no trait, R-Canon clause 2).
                if got.is_none()
                    && !ran(&r)
                    && crate::Analysis::new("family.w", &with_main(&src, &t))
                        .accepted()
                        .is_some()
                {
                    panic!("accepted at `{t}`, but its run gives {r:?}:\n{src}");
                }
                if must_nest && ran(&r) {
                    panic!(
                        "refused at `{t}` by a cycle of capabilities, or served by a declaration so refused, but its run ends:\n{src}"
                    );
                }
            }
            cycles += usize::from(cycle);
            match (&got, &want) {
                (None, Outcome::Args(_)) => resolved += 1,
                (None, _) => panic!("resolved at `{t}`, the reference {want:?}:\n{src}"),
                (Some(Unresolved::Limit { .. }), Outcome::Diverges) => spent += 1,
                (Some(Unresolved::Limit { .. }), _) => {
                    panic!("spent the budget at `{t}`, the reference {want:?}:\n{src}")
                }
                (Some(why), Outcome::Args(_)) => {
                    panic!(
                        "refused at `{t}`{}, the reference resolves:\n{src}",
                        why.because()
                    )
                }
                (Some(why), _) => {
                    refused += 1;
                    handler_refused += usize::from(matches!(
                        why,
                        Unresolved::Cap { .. } | Unresolved::Handler { .. }
                    ));
                }
            }
        }
    }
    eprintln!(
        "resolved {resolved}, refused {refused} ({handler_refused} by a handler's capability or bound, {cycles} by a cycle of capabilities), spent {spent}; {declared_cycles} capabilities refused so at their declaration; {runs} roots run"
    );
    assert!(resolved > 30_000, "the sample resolves");
    assert!(spent >= 30, "the sample holds resolutions past the budget");
    assert!(
        handler_refused >= 500,
        "the sample holds handlers that refuse"
    );
    assert!(
        cycles >= 20 && declared_cycles >= 20,
        "the sample holds capability cycles"
    );
}
