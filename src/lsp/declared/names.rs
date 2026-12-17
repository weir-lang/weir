//! The names every surface file has without a `use`: the built-in types, the prelude's effects,
//! ops, types, variants and handlers, and the built-in functions `std::prelude` declares
//! (`PRELUDE`, read once per process off the prelude's Core W), each a `Name`: what it is
//! called, what it names and its declaration on one line. Completion lists them; `typing`
//! resolves a built-in or prelude type, and the enum of a prelude variant, by them.

use std::sync::LazyLock;

use crate::syntax::{Builtin, TYPE_KEYWORDS};
use crate::{Analysis, print};

/// A name every surface file has: what it is called, what it names, and its declaration on one
/// line (or what it is, where it has none to show).
#[derive(Clone, Copy)]
pub(in crate::lsp) struct Name {
    pub(in crate::lsp) label: &'static str,
    pub(in crate::lsp) named: Named,
    pub(in crate::lsp) detail: &'static str,
}

/// What a name of the prelude names.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::lsp) enum Named {
    BuiltinType,
    Effect,
    Op,
    Struct,
    Enum,
    Variant,
    Handler,
    BuiltinFn,
}

fn row(label: &'static str, named: Named, detail: &'static str) -> Name {
    Name {
        label,
        named,
        detail,
    }
}

/// The enum of the prelude whose variant is named `variant` (`Option` of `Some`).
pub(super) fn prelude_enum(variant: &str) -> Option<&'static str> {
    (PRELUDE.enums.iter())
        .find(|(_, vs)| vs.iter().any(|v| v.label == variant))
        .map(|(e, _)| *e)
}

/// `name` when it names a built-in or prelude type, as the prelude's table holds it.
pub(super) fn static_type_name(name: &str) -> Option<&'static str> {
    (PRELUDE.names.iter())
        .find(|i| {
            i.label == name && matches!(i.named, Named::BuiltinType | Named::Struct | Named::Enum)
        })
        .map(|i| i.label)
}

/// What every surface file names without a `use`.
pub(in crate::lsp) struct Prelude {
    /// The built-in types, then the prelude's effects, their ops, its types, variants and
    /// handlers, then the built-in functions.
    pub(in crate::lsp) names: Vec<Name>,
    /// Each prelude effect's ops.
    effects: Vec<(&'static str, Vec<Name>)>,
    /// Each prelude enum's variants.
    pub(in crate::lsp) enums: Vec<(&'static str, Vec<Name>)>,
}

/// The prelude's names, read once.
pub(in crate::lsp) static PRELUDE: LazyLock<Prelude> = LazyLock::new(Prelude::read);

impl Prelude {
    /// Off the prelude's parsed Core W (`prelude::PRELUDE`): an op's detail is its Core W
    /// declaration.
    fn read() -> Prelude {
        // Read once per process, so its text lives as long as the process.
        fn keep(s: String) -> &'static str {
            s.leak()
        }
        let an = Analysis::new("prelude.w", "");
        let mut p = Prelude {
            names: (TYPE_KEYWORDS.iter())
                .filter(|t| **t != "dyn")
                .map(|t| row(t, Named::BuiltinType, "built-in type"))
                .collect(),
            effects: Vec::new(),
            enums: Vec::new(),
        };
        if let Ok(prog) = an.program() {
            for e in &prog.effects {
                let decl = keep(print::effect_decl(e, None));
                let mut lines = decl.lines();
                let head = lines.next().unwrap_or_default();
                let head = head.split(" {").next().unwrap_or(head);
                let name = keep(e.name.clone());
                p.names.push(row(name, Named::Effect, head));
                let ops: Vec<Name> = lines
                    .filter_map(|l| {
                        let l = l.split(" // ").next()?.trim().trim_end_matches(';');
                        let name = l.split_once("op ")?.1;
                        let name = name.split(['(', '<']).next()?;
                        Some(row(name, Named::Op, l))
                    })
                    .collect();
                p.names.extend(ops.iter().copied());
                p.effects.push((name, ops));
            }
            for s in &prog.structs {
                p.names
                    .push(row(keep(s.name.clone()), Named::Struct, "prelude struct"));
            }
            for e in &prog.enums {
                let name = keep(e.name.clone());
                p.names.push(row(name, Named::Enum, "prelude enum"));
                let variants: Vec<Name> = (e.variants.iter())
                    .map(|v| {
                        let detail = keep(format!("{}::{}", e.name, v.name));
                        row(&detail[e.name.len() + 2..], Named::Variant, detail)
                    })
                    .collect();
                p.names.extend(variants.iter().copied());
                p.enums.push((name, variants));
            }
            for h in &prog.handlers {
                p.names
                    .push(row(keep(h.name.clone()), Named::Handler, "prelude handler"));
            }
        }
        // The built-ins `std::prelude` declares; another needs its home's `use`, which brings
        // its declaration into scope as any item.
        p.names.extend(
            (Builtin::all())
                .filter(|b| crate::stdlib::builtin_home(b.name()) == Some(crate::stdlib::PRELUDE))
                .map(|b| row(b.name(), Named::BuiltinFn, "built-in function")),
        );
        p
    }
}

/// The ops of the prelude effect named `name`, if there is one.
pub(in crate::lsp) fn ops_of(name: &str) -> Option<&'static [Name]> {
    let found = PRELUDE.effects.iter().find(|(e, _)| *e == name);
    found.map(|(_, ops)| ops.as_slice())
}
