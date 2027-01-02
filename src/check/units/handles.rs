//! What crosses an export as a handle (R-ExportHandle): a value of a type declared `export "C"`,
//! which the library keeps for C between calls and C has by a number.

use super::*;

/// What an export does with the value a handle names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum HandleUse {
    Shared,
    Exclusive,
    Owned,
}

impl Index<'_> {
    /// Whether `t` is of a type declared `export "C"`.
    pub(crate) fn exported(&self, t: &Ty) -> bool {
        let Ty::Named(n, ..) = t else { return false };
        self.struct_decl(n).is_some_and(|s| s.exported)
            || self.enum_decl(n).is_some_and(|e| e.exported)
    }

    /// What to declare `export "C"` for an export at `at` to have a `t`, an `Option` or a borrow of
    /// it, by a handle: a type of the package's own, not generic.
    pub(super) fn unmarked(&self, t: &Ty, at: Span) -> Option<Rewrite> {
        let it = match t {
            Ty::Borrow(_, of, _) => of,
            t => ctypes::c_nullable(t).unwrap_or(t),
        };
        let Ty::Named(n, ..) = it else { return None };
        let (of, span, name, tparams) = match (self.struct_decl(n), self.enum_decl(n)) {
            (Some(s), _) => (
                "struct",
                s.span,
                s.shown.as_ref().unwrap_or(&s.name),
                &s.tparams,
            ),
            (_, Some(e)) => (
                "enum",
                e.span,
                e.shown.as_ref().unwrap_or(&e.name),
                &e.tparams,
            ),
            _ => return None,
        };
        let packages = &self.program().packages;
        let own = packages.whose(span.file) == packages.whose(at.file);
        (own && tparams.is_empty() && !self.exported(it)).then(|| Rewrite::Export {
            of,
            name: name.clone(),
        })
    }

    /// The type whose value a `t` an export takes is, by a handle, and what the export does with
    /// it.
    pub(crate) fn handle<'t>(&self, t: &'t Ty) -> Option<(&'t Ty, HandleUse)> {
        let (of, how) = match t {
            Ty::Borrow(Mutability::Shared, of, _) => (&**of, HandleUse::Shared),
            Ty::Borrow(Mutability::Mut, of, _) => (&**of, HandleUse::Exclusive),
            t => (t, HandleUse::Owned),
        };
        self.exported(of).then_some((of, how))
    }

    /// The type of the value an export that answers a `t` hands C by a handle, and whether it may
    /// answer that there is none.
    pub(crate) fn handed<'t>(&self, t: &'t Ty) -> Option<(&'t Ty, bool)> {
        let some = ctypes::c_nullable(t);
        let of = some.unwrap_or(t);
        self.exported(of).then_some((of, some.is_some()))
    }

    /// Whether nothing in a `t`, C storage, is a value C has no way to end, a `drop`'s or a
    /// `linear` one.
    pub(crate) fn c_plain(&self, t: &Ty) -> bool {
        !self.is_linear_with(t, TParams::NONE) && !self.must_destroy_with(t, TParams::NONE)
    }
}

impl Checker<'_> {
    /// R-ExportHandle clauses 1 to 3, of each type declared `export "C"`.
    pub(super) fn check_handles(&mut self) {
        let prog = self.idx.program();
        let structs = (prog.structs.iter()).map(|s| (s.exported, &s.name, &s.tparams, s.span));
        let enums = (prog.enums.iter()).map(|e| (e.exported, &e.name, &e.tparams, e.span));
        for (exported, name, tparams, at) in structs.chain(enums) {
            if !exported {
                continue;
            }
            let home = self.idx.homed(name).then(|| prelude::HEAP.into());
            let t = Ty::Named(name.as_str().into(), home, Vec::new());
            let why = match tparams.is_empty() {
                true => self.unkept(&t),
                false => Some("is generic, which C has no name for: export a struct that holds the one it means".into()),
            };
            if let Some(why) = why {
                let msg = format!("C may keep a `{name}` between calls, and it {why}");
                self.err(Rule::ExportHandle, at, msg);
            }
            let exports = || prog.fns.iter().filter(|f| f.export.is_some());
            let is = |of: &Ty| matches!(of, Ty::Named(n, ..) if **n == **name);
            let made = exports().find(|f| self.idx.handed(&f.ret).is_some_and(|(of, _)| is(of)));
            if let Some(f) = made
                && !exports().any(|f| f.params.iter().any(|p| is(&p.ty)))
            {
                let msg = format!(
                    "export `{}` hands C a `{name}`, and no export ends one: write one that takes it by value, or answer an integer that says which it is",
                    f.name
                );
                self.err(Rule::ExportHandle, at, msg);
            }
        }
    }

    /// Why C may not keep a `t` between calls.
    fn unkept(&self, t: &Ty) -> Option<String> {
        if let Some(what) = self.opaque_part(t, self.idx.walk().top()) {
            return Some(format!("holds {what}, which ends with the call"));
        }
        if self.carries_borrow(t) {
            return Some("may hold a borrow, which the value would outlive".into());
        }
        if self.is_fix(t) {
            return Some("may not move, and a handle's value lives in a box".into());
        }
        (!self.portable(t)).then(|| "is not portable, and C may call on any thread".to_string())
    }
}
