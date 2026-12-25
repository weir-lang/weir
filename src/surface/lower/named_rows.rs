//! Named rows (surface.md §3 "Named rows"): `row Device = Alloc, Bells;` is read into the atoms
//! it stands for, and every `with` row that names one into those atoms, before any is lowered.
//! No Core W is made of either.

use std::borrow::Cow;
use std::collections::HashMap;
use std::sync::Arc;

use super::env::Env;
use super::ty::TpNames;
use crate::surface::SRule;
use crate::surface::read::ast;
use crate::syntax::{BoundDecl, Span};

/// Declares `rows`, each by its Core W name, with the atoms of the rows it names in place of
/// their names: a cycle is `S-Name` at the atom that closes it.
pub fn declare(env: &mut Env, rows: &[(String, &ast::RowItem)]) {
    let by_core: HashMap<&str, &ast::RowItem> =
        rows.iter().map(|(core, item)| (&**core, *item)).collect();
    // Each is known before any is read, so that a name resolves to it whatever the order.
    for (core, _) in rows {
        env.decls.declare_named_row(core.clone(), Arc::new([]));
    }
    let mut done: HashMap<&str, bool> = HashMap::new();
    for (core, _) in rows {
        read(env, core, &by_core, &mut done);
    }
}

/// Reads `row` item `core` once: `done` holds each begun, and whether it is read.
fn read<'a>(
    env: &mut Env,
    core: &'a str,
    rows: &HashMap<&'a str, &'a ast::RowItem>,
    done: &mut HashMap<&'a str, bool>,
) {
    if done.contains_key(core) {
        return;
    }
    done.insert(core, false);
    let item = rows[core];
    let mut atoms = Vec::with_capacity(item.atoms.len());
    for a in &item.atoms {
        let file = a.atom.name.span.file;
        if let Some(inner) = env.resolve_named_row_in(file, &a.atom) {
            if !plain(a) {
                not_one_capability(env, a);
                continue;
            }
            // One of an earlier set is read already.
            if let Some((&inner, _)) = rows.get_key_value(inner.as_str()) {
                read(env, inner, rows, done);
                if !done[inner] {
                    let msg = format!("row `{}` is declared through itself", item.name.name);
                    env.err(SRule::Name, a.span, msg);
                    continue;
                }
            }
            let of = env.decls.named_row(&inner).cloned();
            atoms.extend(of.iter().flat_map(|r| r.iter().cloned()));
            continue;
        }
        if let Some(why) = refused(a) {
            env.err(SRule::Name, a.span, why);
            continue;
        }
        if env.resolve_bound_in(file, &a.atom).is_some() {
            let msg = format!(
                "`{0}` is a limit, and a row names what code needs: write `within {0}` at the function",
                a.atom
            );
            env.err(SRule::Name, a.span, msg);
            continue;
        }
        let Some(effect) = env.resolve_effect_atom_in(file, &a.atom) else {
            env.unknown_qual(file, &a.atom, "effect or row", "");
            continue;
        };
        atoms.push(ast::RowAtom {
            by: Some(ast::ByRow {
                row: String::new(),
                effect,
                written: a.span,
            }),
            ..a.clone()
        });
    }
    env.decls.declare_named_row(core.to_string(), atoms.into());
    done.insert(core, true);
}

/// Why a `row` item takes no such atom.
fn refused(a: &ast::RowAtom) -> Option<String> {
    if let Some(n) = &a.name {
        return Some(format!(
            "a named row names no capability: `{}` would be in scope of code that never wrote it; write `{}: {}` in the signature",
            n.name, n.name, a.atom
        ));
    }
    if a.reserve {
        return Some(
            "`reserve` is a `pub fn`'s to say of its own row, not a named row's (R-UnusedCap)"
                .to_string(),
        );
    }
    if let Some(x) = a.bound.inside.first() {
        return Some(format!(
            "`inside({x})` names a capability of the signature that writes it, and a named row is in none: write `{}` with its bound in the signature",
            a.atom
        ));
    }
    a.region.as_ref().filter(|r| r.name != "heap").map(|r| {
        format!(
            "a named row is in no scope of a region: `{}` may serve `heap` or, with no `in`, the region of the code that names the row, not `{}`",
            a.atom, r.name
        )
    })
}

/// Whether `a` is a name alone, as a named row's must be.
fn plain(a: &ast::RowAtom) -> bool {
    a.name.is_none() && a.targs.is_empty() && a.region.is_none() && a.bound.is_empty() && !a.reserve
}

fn not_one_capability(env: &mut Env, a: &ast::RowAtom) {
    let msg = format!(
        "`{0}` is a named row, not one capability: write `{0}` alone, with no name, argument, region or bound",
        a.atom
    );
    env.err(SRule::Name, a.span, msg);
}

/// `row` with each named row in it replaced by its atoms, whose spans are the name's; `tparams`
/// are the type parameters in scope of `row`, which no atom of a named row reads.
pub fn expand<'a>(
    env: &mut Env,
    row: &'a [ast::RowAtom],
    tparams: &TpNames,
) -> Cow<'a, [ast::RowAtom]> {
    if !env.decls.has_named_rows() {
        return Cow::Borrowed(row);
    }
    let named: Vec<Option<String>> = (row.iter())
        .map(|a| match a.by {
            Some(_) => None,
            None => env.resolve_named_row_in(a.atom.name.span.file, &a.atom),
        })
        .collect();
    if named.iter().all(Option::is_none) {
        return Cow::Borrowed(row);
    }
    let mut out: Vec<ast::RowAtom> = Vec::with_capacity(row.len());
    for (a, core) in row.iter().zip(named) {
        let Some(core) = core else {
            out.push(a.clone());
            continue;
        };
        if !plain(a) {
            not_one_capability(env, a);
        }
        let of = env.decls.named_row(&core).cloned().unwrap_or_default();
        note_use(env, a.span, &core, &of, tparams);
        let from = out.len();
        out.extend(of.iter().map(|x| ast::RowAtom {
            bound: BoundDecl {
                span: x.bound.span.map(|_| a.span),
                ..x.bound.clone()
            },
            span: a.span,
            with: a.with,
            gap: None,
            comma: None,
            by: x.by.as_ref().map(|by| ast::ByRow {
                row: core.clone(),
                ..by.clone()
            }),
            ..x.clone()
        }));
        // The name's own place in the row, which a fix taking an atom of it out reads.
        if out.len() > from {
            out[from].gap = a.gap;
            out.last_mut().expect("one at least").comma = a.comma;
        }
    }
    Cow::Owned(out)
}

/// Records what the name at `at` stands for, for the messages about its atoms.
fn note_use(env: &mut Env, at: Span, core: &str, atoms: &[ast::RowAtom], tparams: &TpNames) {
    let atoms = (atoms.iter())
        .filter_map(|a| {
            let by = a.by.as_ref()?;
            // The file may name the effect otherwise than the row's module does; what follows
            // the name is the row's text, whose types and effects read alike only in its file
            // and under no type parameter.
            let spelled = match by.written.file == at.file {
                true if a.targs.is_empty() || tparams.is_empty() => Some(a.atom.to_string()),
                false if a.targs.is_empty() && a.bound.row.is_none() => {
                    env.scope.spelling_in(at.file, &by.effect)
                }
                _ => None,
            };
            Some(super::env::RowUseAtom {
                effect: by.effect.clone(),
                written: by.written,
                name: Span {
                    lo: a
                        .atom
                        .module
                        .first()
                        .map_or(a.atom.name.span.lo, |m| m.span.lo),
                    ..a.atom.name.span
                },
                spelled,
            })
        })
        .collect();
    let row = core.to_string();
    env.records.row_use(at, super::env::RowUse { row, atoms });
}
