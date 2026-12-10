//! W-Type: every struct and enum has a finite size, and monomorphisation instantiates finitely
//! many items.

use super::*;

/// The struct and enum types a value of `t` holds inline: through `Mutex` and `Atomic` cells,
/// never behind a pointer, handle, owner, continuation, queue or closure.
fn inline_named(t: &Ty, out: &mut Vec<Ty>) {
    match t {
        Ty::Named(..) => out.push(t.clone()),
        Ty::Mutex(t) | Ty::Atomic(t) | Ty::Array(_, t) => inline_named(t, out),
        scalar_ty!()
        | Ty::Boxed(..)
        | Ty::Borrow(..)
        | Ty::RRef(..)
        | Ty::Ptr(..)
        | Ty::Slice(..)
        | Ty::Gen(..)
        | Ty::Rc(..)
        | Ty::Cont(..)
        | Ty::Queue(..)
        | Ty::Slots(..)
        | Ty::Owner(..)
        | Ty::Fn(..)
        | Ty::Dyn(..)
        | Ty::Mem(_)
        | Ty::Param(_) => {}
    }
}

impl<'p> Checker<'p> {
    /// W-Type: a struct or enum that holds itself by value, directly, mutually or as the
    /// argument of a type that stores it inline (`Option<S>`, `Mutex[S]`, a generic field), has
    /// no finite size. Boxes, references, handles, region owners and closures break the cycle.
    pub(in crate::check) fn check_finite_types(&mut self) {
        let prog = self.idx.program();
        let items: Vec<_> = (prog.structs.iter())
            .map(|s| (&s.name, &s.tparams, s.span, "field"))
            .chain((prog.enums.iter()).map(|e| (&e.name, &e.tparams, e.span, "payload")))
            .collect();
        let cyclic = self.mention_cycles();
        for (name, tps, span, what) in items {
            // A type whose declarations mention no path back to it holds no instance of itself.
            if !cyclic.contains(name.as_str()) {
                continue;
            }
            let own = tps.iter().map(|tp| Ty::Param(tp.name.clone())).collect();
            let root = Ty::Named(name.as_str().into(), None, own);
            if self.holds_by_value(name, &root, &mut HashSet::new()) {
                self.err(
                    Rule::Type,
                    span,
                    format!("`{name}` holds itself by value, so it has no finite size: put the recursive {what} in a `Box`"),
                );
            }
        }
    }

    /// The structs and enums on a cycle of the graph whose edges go from a declaration to each
    /// struct or enum its fields or payloads name anywhere: every type `holds_by_value` meets
    /// below one is named by a declaration it reaches here, so one off every cycle holds none
    /// of itself, and the walk per type is spared where nothing leads back (a chain of N
    /// structs took N walks of up to N types each).
    fn mention_cycles(&self) -> HashSet<&'p str> {
        fn names<'t>(t: &'t Ty, out: &mut Vec<&'t str>) {
            match t {
                Ty::Named(n, ..) => out.push(n),
                Ty::Owner(_, _, ts) => ts.iter().for_each(|a| names(a, out)),
                _ => {}
            }
            t.args().for_each(|(_, a)| names(a, out));
        }
        // Each name as `Index::fields_at` resolves it: a struct before an enum of that name.
        let idx = &self.idx;
        let named = idx.type_names();
        let decls: Vec<(&'p str, Vec<&'p Ty>)> = named
            .map(|n| match idx.struct_decl(n) {
                Some(s) => (n, s.fields.iter().map(|f| &f.ty).collect()),
                None => {
                    let e = idx.enum_decl(n).expect("an enum of the index");
                    (
                        n,
                        e.variants
                            .iter()
                            .flat_map(|v| &v.fields)
                            .map(|(t, _)| t)
                            .collect(),
                    )
                }
            })
            .collect();
        let at: HashMap<&str, usize> = (decls.iter().enumerate()).map(|(i, d)| (d.0, i)).collect();
        let edges: Vec<Vec<usize>> = (decls.iter())
            .map(|(_, tys)| {
                let mut ns = Vec::new();
                tys.iter().for_each(|t| names(t, &mut ns));
                ns.iter().filter_map(|n| at.get(n).copied()).collect()
            })
            .collect();
        let mut out = HashSet::new();
        for members in super::index::tarjan(&edges) {
            let on_cycle = members.len() > 1 || edges[members[0]].contains(&members[0]);
            if on_cycle {
                out.extend(members.iter().map(|&m| decls[m].0));
            }
        }
        out
    }

    /// Whether `t`, an instance of a struct or enum, holds an instance of `root` inline. `seen`
    /// holds each instance entered, so a cycle through other types, reported at their own
    /// declaration, ends where it repeats one; in a program with an expansive cycle, whose
    /// instances never repeat, it holds declarations instead (`Index::finite`). A declaration
    /// met again with other arguments is no cycle: `Option<C>` inside `Option<B>` (decision
    /// 11675; cut by name, `struct B { n: Option<C> } struct C { n: Option<B> }` passed).
    fn holds_by_value(&self, root: &str, t: &Ty, seen: &mut HashSet<Ty>) -> bool {
        let Ty::Named(n, _, args) = t else {
            return false;
        };
        let mut kids = Vec::new();
        for f in self.idx.fields_at(n, args).unwrap_or_default() {
            inline_named(&f, &mut kids);
        }
        let finite = self.idx.finite();
        kids.into_iter().any(|k| match &k {
            Ty::Named(m, ..) if m == root => true,
            _ => {
                let key = if finite { k.clone() } else { k.erase_args() };
                seen.insert(key) && self.holds_by_value(root, &k, seen)
            }
        })
    }

    /// W-Type: monomorphisation instantiates finitely many items.
    pub(in crate::check) fn check_finite_instances(&mut self) {
        let reports: Vec<(Span, String)> = self.idx.expansive_reports().collect();
        for (span, msg) in reports {
            self.err(Rule::Type, span, msg);
        }
    }
}
