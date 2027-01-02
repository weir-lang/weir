//! Declarations: the program's item lists and each effect, struct, enum, handler and function
//! as `KW.Program` holds it, with their type and capability parameters, bounds and parameters;
//! a declaration outside the fragment is refused where it is written.

use std::collections::HashSet;

use super::{
    Res, W, allocator, bound_refuses, kept_effect, kept_handler, names_home, names_storage,
    unbranded_released, user,
};
use crate::syntax::{
    BoundAttr, BoundDecl, BoundOptIn, BoundRowAtom, Builtin, CapParam, Clause, ConstDecl, Destr,
    Dispatch, DropDecl, EffectDecl, EnumDecl, Evaluable, FnDecl, HandlerAttrs, HandlerDecl,
    Interfaces, ItemId, ItemRef, OpDecl, Param, ParamSort, Policy, Program, Recv, RegionClass,
    Span, StructDecl, Ty, TypeParam, VariantDecl,
};

/// Whether `t` names a slice, which the kernel does not represent.
fn names_slice(t: &Ty) -> bool {
    match t {
        Ty::Slice(_) => true,
        Ty::Borrow(_, t, _) => names_slice(t),
        _ => false,
    }
}

/// Whether `prog`'s committed interfaces are std's alone, as a program with no `weir.pkg` reads
/// them: each entry a std function's whose body is loaded, nothing unpublished, no library. A
/// caller reads from such an entry the summary its body is checked to
/// (`std_entries_read_back_as_their_bodies_publish`), and R-Interface reports nothing in std's
/// files, whose suite keeps them blessed; so the model, which reads bodies, sees what weir does.
fn std_interfaces_only(prog: &Program) -> bool {
    let std_fns: HashSet<&str> = (prog.fns.iter())
        .filter(|f| prog.std_files.contains(&f.span.file))
        .map(|f| f.name.as_str())
        .collect();
    let Interfaces {
        entries,
        unpublished,
        lib,
        imports,
        unentered: _,
        run: _,
        rows: _,
    } = &prog.interfaces;
    (entries.iter()).all(|(n, e)| !e.opaque && std_fns.contains(n.as_str()))
        && unpublished.is_empty()
        && imports.is_empty()
        && !lib
}

/// R-Spawn clause 15 (region handing) is what keeps a parameter native code marks `noalias` (a
/// borrow) off the region storage its unit writes through another parameter naming the region:
/// `KW.check` does not transcribe the clause, and Kernel W's `noalias` stuck state fires on a
/// program that needs it (decision 8171's `region-handing-unmodelled` rows). The clause judges
/// each position of a parameter's type not naming the storage the unit writes, a position that
/// holds a borrow handing on all its argument reaches; so a function or op with a parameter
/// naming a region stays outside beside a borrow parameter, and where a parameter whose region
/// the unit may write holds a borrow under its outer borrows (`&Ref[_] S`, `S` with a borrow
/// field) or another parameter's value may hold one (`holds_borrow`). So does a handler given a
/// capability, over its fields. A function may write any region its parameters name (its body's
/// writes); an op only what its parameter types name through `Ref` and `Gen` handles or a type
/// parameter (`Checker::declared_puts`).
fn region_beside_borrow(prog: &Program, params: &[Param], op: bool) -> bool {
    let names = |t: &Ty| {
        let mut rs = Vec::new();
        t.regions(&mut rs);
        !rs.is_empty()
    };
    let writes = |t: &Ty| match op {
        true => names_handle(prog, t, &mut Vec::new()),
        false => names(t),
    };
    // A bare type parameter's position names the storage behind its values, which is what a
    // write through it writes: no part of it is apart from that.
    let under_borrows = |mut t: &Ty| {
        while let Ty::Borrow(_, u, _) = t {
            t = u;
        }
        !matches!(t, Ty::Param(_)) && holds_borrow(prog, t, &mut Vec::new())
    };
    let others = |i: usize, test: &dyn Fn(&Ty) -> bool| {
        (params.iter().enumerate()).any(|(j, q)| j != i && test(&q.ty))
    };
    (params.iter().enumerate()).any(|(i, p)| {
        (names(&p.ty) && others(i, &|t| matches!(t, Ty::Borrow(..))))
            || (writes(&p.ty)
                && (under_borrows(&p.ty) || others(i, &|t| holds_borrow(prog, t, &mut Vec::new()))))
    })
}

/// The struct or enum `n`'s field and payload types, if it is one.
fn members<'a>(prog: &'a Program, n: &str) -> Option<Vec<&'a Ty>> {
    if let Some(s) = prog.structs.iter().find(|s| s.name == n) {
        Some(s.fields.iter().map(|f| &f.ty).collect())
    } else {
        let e = prog.enums.iter().find(|e| e.name == n)?;
        let payloads = e.variants.iter().flat_map(|v| &v.fields);
        Some(payloads.map(|(t, _)| t).collect())
    }
}

/// Whether a value of type `t` reaches a `Ref` or `Gen` handle or a type parameter's value,
/// through the borrows, boxes, fields and payloads the fragment has: the storage an op's
/// parameter types hand its clause to write (`Index::handle_storage`).
fn names_handle<'a>(prog: &'a Program, t: &'a Ty, seen: &mut Vec<&'a str>) -> bool {
    match t {
        Ty::RRef(..) | Ty::Gen(..) | Ty::Param(_) => true,
        Ty::Borrow(_, u, _) | Ty::Boxed(_, u) => names_handle(prog, u, seen),
        Ty::Named(n, _, args) => {
            if args.iter().any(|u| names_handle(prog, u, seen)) {
                return true;
            }
            if seen.contains(&n.as_str()) {
                return false;
            }
            seen.push(n.as_str());
            let fields = members(prog, n.as_str()).unwrap_or_default();
            fields.into_iter().any(|u| names_handle(prog, u, seen))
        }
        _ => false,
    }
}

/// Whether a value of type `t` may hold a borrow, over the types the fragment has: a borrow, a
/// type parameter's value, or a handle, continuation, queue, owner, struct or enum whose
/// contents, fields or payloads may (`seen` the structs and enums being read).
fn holds_borrow<'a>(prog: &'a Program, t: &'a Ty, seen: &mut Vec<&'a str>) -> bool {
    match t {
        Ty::Borrow(..) | Ty::Param(_) => true,
        Ty::Boxed(_, u) | Ty::RRef(_, u) | Ty::Gen(_, u) | Ty::Cont(u, _) | Ty::Queue(u, _) => {
            holds_borrow(prog, u, seen)
        }
        Ty::Owner(_, _, ts) => ts.iter().any(|u| holds_borrow(prog, u, seen)),
        Ty::Named(n, _, args) => {
            if args.iter().any(|u| holds_borrow(prog, u, seen)) {
                return true;
            }
            if seen.contains(&n.as_str()) {
                return false;
            }
            seen.push(n.as_str());
            let fields = members(prog, n.as_str()).unwrap_or_default();
            fields.into_iter().any(|u| holds_borrow(prog, u, seen))
        }
        _ => false,
    }
}

impl<'p> W<'p> {
    pub(super) fn program(&mut self) -> Res {
        let prog = self.prog;
        // `use` lines and std files only add items to the lists below; the rest is derived.
        let Program {
            uses: _,
            std_files,
            implicit_files: _,
            // Read through `std_files`: std is the one package a kernel program loads.
            packages: _,
            effects,
            limits: bounds,
            structs,
            enums,
            fns,
            externs,
            handlers,
            consts,
            canons,
            canon_bounds: _,
            const_refs: _,
            unsafes: _,
            // `unsafe` is outside Kernel W.
            unsafe_panics: _,
            items: _,
            interfaces,
            // Only a rejected surface program's check reads it: no kernel run gets one.
            absent: _,
            // The std items no user item reaches, which no kernel item names either.
            unreached: _,
        } = prog;
        for b in bounds.iter().filter(|b| user(b.span)) {
            self.enter(Some(b.span));
            self.reject("`limit`", b.span)?;
        }
        for x in externs {
            self.enter(Some(x.span));
            self.reject("`extern`", x.span)?;
        }
        // The model sees a `const` only as its literal, so an initialiser weir rejects (R-Bound,
        // R-Comptime) has nothing to transcribe, used or not.
        for c in consts.iter().filter(|c| c.eval.value().is_none()) {
            self.enter(Some(c.span));
            self.reject(format_args!("`const` `{}` without a value", c.name), c.span)?;
        }
        // Nor does it see what an initialiser calls, so not whether one of the program's own
        // runs a function of std, the one other package a kernel program loads (R-Comptime
        // clause 8); std's own `const`s stay inside std.
        let own = |c: &&ConstDecl| user(c.span) && !std_files.contains(&c.span.file);
        if !std_files.is_empty() && consts.iter().any(|c| own(&c)) {
            let graph = crate::check::ConstGraph::new(prog);
            let std = prog.packages.whose(std_files[0]);
            let of_std: HashSet<ItemId> = (fns.iter())
                .filter(|f| prog.packages.whose_item(ItemRef::Fn(f)) == std)
                .map(|f| f.span.item)
                .collect();
            let crosses =
                |c: &&ConstDecl| graph.reach(c.span.item).iter().any(|i| of_std.contains(i));
            if let Some(c) = consts.iter().filter(own).find(crosses) {
                self.enter(Some(c.span));
                self.reject(format_args!("`const` `{}` reaching std", c.name), c.span)?;
            }
        }
        let user_enums = || (enums.iter()).filter(|e| user(e.span));
        for e in user_enums() {
            let attrs = [
                (!e.tparams.is_empty(), "generic `enum`"),
                (e.exported, "`export` enum"),
                (e.fix, "`fix` enum"),
                (e.affine, "`affine` enum"),
                (e.align.is_some(), "`align` enum"),
            ];
            self.enter(Some(e.span));
            for (_, a) in attrs.into_iter().filter(|(on, _)| *on) {
                self.reject(a, e.span)?;
            }
        }
        for e in (effects.iter()).filter(|e| user(e.span) && !e.tparams.is_empty()) {
            self.enter(Some(e.span));
            self.reject("generic `effect`", e.span)?;
        }
        // The model's one inclusion is the prelude's `effect Alloc : Free` (`includesEffect`).
        for e in (effects.iter()).filter(|e| user(e.span) && !e.parents.is_empty()) {
            self.enter(Some(e.span));
            self.reject("effect inclusion `effect E : P`", e.span)?;
        }
        for c in canons {
            self.enter(Some(c.span));
            self.reject("`canon` declaration", c.span)?;
        }
        for e in effects {
            self.enter(Some(e.span));
            for o in &e.ops {
                if o.row.is_some() {
                    self.reject("an op's `row`", o.span)?;
                }
                if o.terminates {
                    self.reject("an op's `terminates`", o.span)?;
                }
                if let Some(e) = o.ensures.first() {
                    self.reject("an op's `ensures`", e.fact.span)?;
                }
            }
        }
        // The model reports W-Name for a repeated item name too, but resolves a repeat to its
        // first declaration where weir's index keeps the last: such programs stay outside.
        // Variants share the item namespace, the prelude's (`Some`) included. Weir reads the
        // names of every item, an unreached std item's too.
        let mut names = std::collections::HashSet::new();
        let whole = self.whole;
        for (n, span) in crate::check::namespace(whole) {
            if !names.insert(n) || Builtin::from_name(n).is_some() {
                let variant = |e: &&EnumDecl| e.variants.iter().any(|v| v.span == span);
                self.enter(Some(
                    whole.enums.iter().find(variant).map_or(span, |e| e.span),
                ));
                self.reject(format_args!("a repeated or built-in item name `{n}`"), span)?;
            }
        }
        let recursive: Vec<&EnumDecl> = (user_enums())
            .filter(|e| self.recursive_enum(&e.name))
            .collect();
        for e in recursive {
            self.enter(Some(e.span));
            self.reject("recursive `enum`", e.span)?;
        }
        self.open('{');
        let effects = (effects.iter()).filter(|e| kept_effect(e));
        self.key("effects").list(effects, |w, e| w.effect(e))?;
        // Prelude structs and fns are generic (`Buf`): a user program reaching one takes a type
        // argument, which is outside the fragment where it is written.
        let structs = (structs.iter()).filter(|s| user(s.span));
        self.key("structs").list(structs, |w, s| w.struct_decl(s))?;
        self.key("enums")
            .list(user_enums(), |w, e| w.enum_decl(e))?;
        let handlers = (handlers.iter()).filter(|h| kept_handler(h));
        self.key("handlers").list(handlers, |w, h| w.handler(h))?;
        let fns = (fns.iter()).filter(|f| user(f.span));
        self.key("fns").list(fns, |w, f| w.fn_decl(f))?;
        // R-Interface reads committed `.iface` files, which the model lacks; std's alone are
        // what its bodies publish (`std_interfaces_only`).
        if *interfaces != Interfaces::default() && !std_interfaces_only(self.whole) {
            self.enter(None);
            self.reject("package interfaces", Span::default())?;
        }
        self.close('}');
        Ok(())
    }

    /// An effect name a user item may mention: not one of the prelude effects left out.
    fn effect_name(&mut self, name: &str, span: Span) -> Res {
        self.note_name(name);
        let left_out = self.ix.effect_left_out(name);
        if left_out {
            self.reject(format_args!("prelude effect `{name}`"), span)?;
        }
        self.str(name);
        Ok(())
    }

    fn effect(&mut self, e: &'p EffectDecl) -> Res {
        // `parents` and a user effect's `tparams` are gated in `program`.
        let EffectDecl {
            name,
            parents: _,
            ops,
            span,
            tparams,
        } = e;
        self.enter(Some(*span));
        // A census goes on into a generic user effect, whose `T`s are its parameters.
        if user(*span) {
            self.tparams = tparams;
        }
        let mut dflts = Vec::new();
        crate::syntax::fill_type_defaults(tparams, &mut dflts);
        let default_sub: Vec<(String, Ty)> = (tparams.iter().map(|tp| tp.name.clone()))
            .zip(dflts)
            .collect();
        self.open('{');
        self.field("name", name);
        // The prelude's `Alloc` and `Free` are capabilities only unless the program handles one
        // (S6 R7): no other fragment program performs their ops or handles them, so each op is
        // its kind and name, with no parameters and a `unit` result (the `Layout` and `Mem` types
        // stay outside), which keeps those programs' statements (`W2.rootOp`'s `unit` results).
        let bare = !user(*span) && allocator(name) && !self.allocators;
        // A prelude op over bytes (`Stderr.write_bytes`) is left out: `Slice` is outside the
        // fragment, so no exported program performs it, and the model's `Stderr` is `write`.
        let ops =
            (ops.iter()).filter(|o| user(*span) || !o.params.iter().any(|p| names_slice(&p.ty)));
        self.key("ops").list(ops, |w, op| {
            // `row`, `terminates` and `ensures` are gated in `program`.
            let OpDecl {
                kind,
                name: op_name,
                params,
                ret,
                ret_span,
                row: _,
                terminates: _,
                ensures: _,
                span: op_span,
            } = op;
            if bare {
                w.open('{');
                w.key("kind").kind(*kind);
                w.field("name", op_name);
                w.key("params").list([], |_, ()| Ok(()))?;
                w.field("ret", "unit");
                w.line("line", *op_span);
                w.key("keeps").list([], |_, ()| Ok(()))?;
                w.close('}');
                return Ok(());
            }
            // A perform's result is instantiated at the instance's region (`KW.check.performTy`,
            // R-Home clause 14), its operands are checked against the op's parameter types as
            // declared: one naming `heap` would not meet `main`'s heap boxes, which are in its
            // ambient region.
            let mut regions = Vec::new();
            for p in params {
                p.ty.regions(&mut regions);
            }
            if regions.iter().any(|r| r == crate::prelude::HEAP) {
                w.reject("`heap` in an op parameter", *op_span)?;
            }
            if region_beside_borrow(w.prog, params, true) {
                w.reject(
                    "an op parameter naming a region beside a borrow (R-Spawn clause 15)",
                    *op_span,
                )?;
            }
            w.open('{');
            w.key("kind").kind(*kind);
            w.field("name", op_name);
            w.resize_param = allocator(name) && op_name == "resize";
            w.key("params").list(params, |w, p| {
                // `held` marks only a `fn` type, which `ty` keeps outside; `keep` is `keeps`.
                let Param {
                    name,
                    ty,
                    held: _,
                    keep: _,
                    group: _,
                    mutable: _,
                    out: _,
                    span: _,
                    ty_span,
                } = p;
                w.open('{');
                w.field("name", name);
                w.key("ty").ty(&ty.subst_ty(&default_sub), *ty_span)?;
                w.close('}');
                Ok(())
            })?;
            w.resize_param = false;
            w.key("ret").ty(&ret.subst_ty(&default_sub), *ret_span)?;
            w.line("line", *op_span);
            // R-HandOut clause 4: what a clause stores through a parameter may borrow these.
            let keeps = params.iter().filter(|p| p.keep);
            w.key("keeps").list(keeps, |w, p| {
                w.str(&p.name);
                Ok(())
            })?;
            w.close('}');
            Ok(())
        })?;
        self.line("line", *span);
        self.close('}');
        self.tparams = &[];
        Ok(())
    }

    fn struct_decl(&mut self, s: &'p StructDecl) -> Res {
        let StructDecl {
            exported,
            name,
            shown: _,
            destr,
            fix,
            affine,
            copy,
            align,
            unsafe_portable,
            invariant,
            fields,
            on_abort,
            drop,
            span,
            tparams,
        } = s;
        self.enter(Some(*span));
        if !tparams.is_empty() {
            self.reject("generic `struct`", *span)?;
        }
        // A census goes on into a generic struct, whose `T`s are its parameters.
        self.tparams = tparams;
        let attrs = [
            (*exported, "`export` struct"),
            (*fix, "`fix` struct"),
            (*affine, "`affine` struct"),
            (on_abort.is_some(), "`on_abort =` struct"),
            (!invariant.is_empty(), "struct `invariant`"),
            (unsafe_portable.is_some(), "`unsafe portable` struct"),
            (align.is_some(), "`align` struct"),
        ];
        for (_, a) in attrs.into_iter().filter(|(on, _)| *on) {
            self.reject(a, *span)?;
        }
        // An owned struct (R-Home clause 15): a homed struct whose owner field owns its home.
        // `KW.check` gives a struct literal no home from an owner moved into it (W-Type there).
        if fields.iter().any(|f| names_home(&f.ty))
            && let Some(f) = fields.iter().find(|f| matches!(f.ty, Ty::Owner(..)))
        {
            self.reject("owned struct (an owner field in a homed struct)", f.ty_span)?;
        }
        // Glue consumes a linear field through `self.f` (R3), or owes it (R-Linear clause 5).
        self.open('{');
        self.field("name", name);
        self.field("destr", destr.name());
        self.key("copy").bool(*copy);
        self.key("fields").list(fields, |w, f| {
            // The parser writes none of the flags on a struct field.
            let Param {
                name,
                ty,
                held: _,
                keep: _,
                group: _,
                mutable: _,
                out: _,
                span,
                ty_span,
            } = f;
            w.open('{');
            w.field("name", name);
            if names_storage(ty) {
                return w.reject("`Mem` or `Layout` in a field", *ty_span);
            }
            w.key("ty").ty(ty, *ty_span)?;
            w.line("line", *span);
            w.close('}');
            Ok(())
        })?;
        let (drop_caps, drop_body) = match drop {
            Some(DropDecl { caps, body }) => (&caps[..], Some(body)),
            None => (&[][..], None),
        };
        self.key("drop");
        match drop_body {
            None => self.null(),
            Some(b) => self.scoped(drop_caps, |w| w.block(b))?,
        }
        // Glue resolution admits a region only off an `Alloc` or `Free` (decision 2822, R-DropRow
        // clause 15), which `KW.check`'s `glueEnv` does not transcribe for an indexed capability
        // of another effect.
        if let Some(c) = (drop_caps.iter())
            .find(|c| c.region.is_some() && !matches!(c.effect.as_str(), "Alloc" | "Free"))
        {
            self.reject(
                "region-indexed glue capability of a non-allocator effect",
                c.span,
            )?;
        }
        self.key("dropCaps").cap_params(drop_caps)?;
        // Where R-Linear reports a linear field the glue leaves owned (`unconsumed_fields`).
        match drop_body {
            Some(b) => self.line("dropLine", b.span),
            None => self.key("dropLine").num(0),
        }
        self.line("line", *span);
        self.close('}');
        self.tparams = &[];
        Ok(())
    }

    fn enum_decl(&mut self, e: &'p EnumDecl) -> Res {
        // `fix`, `affine`, `align` and `tparams` are gated in `program`.
        let EnumDecl {
            exported: _,
            name,
            shown: _,
            destr,
            fix: _,
            affine: _,
            copy,
            align: _,
            variants,
            span,
            tparams,
        } = e;
        self.enter(Some(*span));
        // A census goes on into a generic enum, whose `T`s are its parameters.
        self.tparams = tparams;
        self.open('{');
        self.field("name", name);
        self.field("destr", destr.name());
        self.key("copy").bool(*copy);
        self.key("variants").list(variants, |w, v| {
            let VariantDecl {
                name,
                shown: _,
                fields,
                names,
                span,
            } = v;
            // The model's payloads are positional, so W-Name's one judgment of these is weir's.
            if (names.iter().enumerate()).any(|(i, n)| names[..i].contains(n)) {
                w.reject("two payload fields of one name", *span)?;
            }
            w.open('{');
            w.field("name", name);
            w.key("payload").list(fields, |w, (t, span)| {
                if names_storage(t) {
                    return w.reject("`Mem` or `Layout` in a payload", *span);
                }
                if let Some(why) = w.payload_outside(t) {
                    w.reject(why, *span)?;
                }
                w.ty(t, *span)
            })?;
            w.line("line", *span);
            w.close('}');
            Ok(())
        })?;
        self.line("line", *span);
        self.close('}');
        self.tparams = &[];
        Ok(())
    }

    /// Whether enum `n` holds itself by value through payloads and struct fields (W-Type's
    /// finite-size walk, which the model transcribes for structs only).
    fn recursive_enum(&self, n: &str) -> bool {
        let mut work = vec![n];
        let mut seen = std::collections::HashSet::new();
        while let Some(m) = work.pop() {
            let held: Vec<&Ty> = match (self.ix.enum_named(m), self.ix.struct_named(m)) {
                (Some(e), _) => e
                    .variants
                    .iter()
                    .flat_map(|v| &v.fields)
                    .map(|(t, _)| t)
                    .collect(),
                (None, Some(s)) => s.fields.iter().map(|f| &f.ty).collect(),
                (None, None) => continue,
            };
            for t in held {
                if let Ty::Named(x, ..) = t {
                    if x == n {
                        return true;
                    }
                    if seen.insert(x.as_str()) {
                        work.push(x);
                    }
                }
            }
        }
        false
    }

    /// Why destroying an enum payload of type `t` leaves the fragment: a continuation or queue,
    /// drop glue or a box, in it or in a struct field it holds by value (Syntax.lean); or a home
    /// it names, which makes the enum homed (R-Home clause 1): `KW.check`'s variant literals take
    /// no home.
    fn payload_outside(&self, t: &Ty) -> Option<&'static str> {
        let mut regions = Vec::new();
        t.regions(&mut regions);
        if regions.iter().any(|r| r == "home") {
            return Some("homed `enum`");
        }
        let mut work = vec![t];
        let mut seen = std::collections::HashSet::new();
        while let Some(t) = work.pop() {
            match t {
                Ty::Cont(..) | Ty::Queue(..) => return Some("continuation or queue payload"),
                Ty::Owner(RegionClass::Tracked | RegionClass::Pool, ..) => {
                    return Some("tracked or pool owner payload");
                }
                Ty::Boxed(..) => return Some("`Box` in a payload"),
                Ty::Named(n, ..) if seen.insert(n.as_str()) => {
                    if let Some(s) = self.ix.struct_named(n) {
                        if s.drop.is_some() {
                            return Some("payload with drop glue");
                        }
                        work.extend(s.fields.iter().map(|f| &f.ty));
                    }
                }
                _ => {}
            }
        }
        None
    }

    /// Whether a value of `t` holds a tracked arena or pool owner, by value, through fields or
    /// behind a borrow or pointer (S6 R6a): in a handler's field such an owner owns the
    /// instance's `_` region, which `KW.check` does not resolve (`handler`).
    fn holds_released_owner(&self, t: &Ty) -> bool {
        let mut work = vec![t];
        let mut seen = std::collections::HashSet::new();
        while let Some(t) = work.pop() {
            match t {
                Ty::Owner(RegionClass::Tracked | RegionClass::Pool, ..) => return true,
                Ty::Borrow(_, t, _) | Ty::Boxed(_, t) | Ty::RRef(_, t) | Ty::Gen(_, t) => {
                    work.push(t)
                }
                Ty::Named(n, ..) if seen.insert(n.as_str()) => {
                    if let Some(s) = self.ix.struct_named(n) {
                        work.extend(s.fields.iter().map(|f| &f.ty));
                    }
                }
                _ => {}
            }
        }
        false
    }

    fn handler(&mut self, h: &'p HandlerDecl) -> Res {
        let HandlerDecl {
            name,
            effect,
            caps,
            fields,
            attrs,
            clauses,
            finally,
            finally_cap,
            span,
            open: _,
            foreign,
            tparams,
            effect_args,
        } = h;
        let HandlerAttrs {
            recv,
            policy,
            dispatch,
            fix,
            destr,
            region_from,
        } = attrs;
        self.enter(Some(*span));
        if !tparams.is_empty() || !effect_args.is_empty() {
            self.reject("generic `handler`", *span)?;
        }
        // A census goes on into a generic handler, whose `T`s are its parameters.
        self.tparams = tparams;
        // W-Root clause 6: the root supplies a foreign effect, which the model's root has not.
        if let Some(f) = foreign {
            self.reject(format!("`{}` handler", f.keyword()), *span)?;
        }
        // S6 R7: a user `Alloc` serves the region its `region c` names; one with no `region`
        // owns a region of its own, released with it (interp.rs `install`), which the model does
        // not make. A `Free` without `region` serves its own region, where nothing is allocated.
        if effect == "Alloc" && region_from.is_none() {
            self.reject("`Alloc` handler without `region`", *span)?;
        }
        let attrs = [
            (*policy == Policy::Strict, "`strict` handler"),
            (*dispatch == Dispatch::Cross, "`cross` handler"),
            (*fix, "`fix` handler"),
            (*destr != Destr::Forget, "handler destruction kind"),
        ];
        for (_, a) in attrs.into_iter().filter(|(on, _)| *on) {
            self.reject(a, *span)?;
        }
        // S6 R6a: a tracked or pool owner in a handler's field owns the instance's `_` region
        // (R-Home), which a `with` site's capability or another field may fix and the handler's
        // ops and clauses name as `_`. `KW.check` does not resolve that region.
        if let Some(f) = fields.iter().find(|f| self.holds_released_owner(&f.ty)) {
            self.reject("handler field holding a tracked or pool owner", f.span)?;
        }
        self.open('{');
        self.field("name", name);
        // A `with` giving its handler a capability judges the handler's fields and ops as a
        // call its callee's parameters: what the clauses write of a region a field or an op
        // parameter names, beside a field that holds a borrow (`region_beside_borrow`).
        let borrows =
            |t: &Ty| matches!(t, Ty::Borrow(..)) || holds_borrow(self.prog, t, &mut Vec::new());
        let handed = (clauses.iter().flat_map(|c| &c.params))
            .any(|p| names_handle(self.prog, &p.ty, &mut Vec::new()));
        if !caps.is_empty()
            && (region_beside_borrow(self.prog, fields, false)
                || handed && fields.iter().any(|f| borrows(&f.ty)))
        {
            self.reject(
                "a handler naming a region beside a borrow field (R-Spawn clause 15)",
                *span,
            )?;
        }
        self.key("caps").cap_params(caps)?;
        if let Some(f) = fields.iter().find(|f| names_storage(&f.ty)) {
            self.reject("`Mem` or `Layout` in a handler field", f.ty_span)?;
        }
        self.key("fields").params(fields)?;
        let muts = fields.iter().filter(|f| f.mutable);
        self.key("mutFields").list(muts, |w, f| {
            w.str(&f.name);
            Ok(())
        })?;
        self.key("effect").effect_name(effect, *span)?;
        self.key("shared").bool(*recv == Recv::Shared);
        self.key("regionFrom");
        match region_from {
            Some(c) => self.str(c),
            None => self.null(),
        }
        let mark = self.cap_scope.len();
        self.push_caps(caps);
        self.key("clauses").list(clauses, |w, c| {
            let Clause {
                kind,
                inline: _,
                op,
                params,
                cont,
                body,
                span,
            } = c;
            w.open('{');
            w.key("kind").kind(*kind);
            w.field("op", op);
            w.resize_param = allocator(effect) && op == "resize";
            w.key("params").params(params)?;
            w.resize_param = false;
            w.key("cont");
            match cont {
                Some(k) => {
                    w.binder(k, *span)?;
                    w.str(k)
                }
                None => w.null(),
            }
            w.key("body").block(body)?;
            w.line("line", *span);
            w.close('}');
            Ok(())
        })?;
        self.key("finallyCap");
        match finally_cap {
            Some(c) => {
                self.binder(c, *span)?;
                self.str(c)
            }
            None => self.null(),
        }
        self.key("finBody");
        // `finally`'s capability is the handler's own, never an allocator's (`allocator handler`).
        if let Some(c) = finally_cap {
            self.cap_scope.push((c.clone(), effect.clone(), false));
        }
        match finally {
            Some(b) => {
                self.block(b)?;
                self.line("finLine", b.span);
            }
            None => {
                self.null();
                self.key("finLine").num(0);
            }
        }
        self.cap_scope.truncate(mark);
        self.line("line", *span);
        self.close('}');
        self.tparams = &[];
        Ok(())
    }

    fn fn_decl(&mut self, f: &'p FnDecl) -> Res {
        let FnDecl {
            public,
            evaluable,
            is_unsafe,
            export,
            test,
            inline: _,
            name,
            caps,
            params,
            ret,
            ret_span,
            limit: bound,
            limit_span: bound_span,
            requires,
            ensures,
            body,
            span,
            tparams,
        } = f;
        self.enter(Some(*span));
        if name == "main" && !tparams.is_empty() {
            self.reject("generic `main`", *span)?;
        }
        if export.is_some() {
            self.reject("`export`", *span)?;
        }
        if *is_unsafe {
            self.reject("`unsafe fn`", *span)?;
        }
        if bound.is_some() {
            self.reject("`within` limit", *bound_span)?;
        }
        // `KW.check` checks only `main` under the root's signatures (W-Root).
        if *test {
            self.reject("`#[test]` function", *span)?;
        }
        // Its body is a compile-time root whose crossings into std the model does not judge
        // (R-Comptime clause 8). One of std's own crosses into nothing, and no `const` of the
        // program's reaches it (`program`): it is a function as any other.
        if *evaluable == Evaluable::Declared && !self.prog.std_files.contains(&span.file) {
            self.reject("`const fn`", *span)?;
        }
        if let Some(r) = requires.first() {
            self.reject("`requires` clause", r.span)?;
        }
        if let Some(e) = ensures.first() {
            self.reject("`ensures` clause", e.fact.span)?;
        }
        self.owner_params = (params.iter())
            .filter(|p| matches!(&p.ty, Ty::Borrow(_, t, _) if unbranded_released(t)))
            .map(|p| p.name.clone())
            .collect();
        self.in_main = name == "main";
        self.regions_written.clear();
        self.open('{');
        self.field("name", name);
        self.key("isPub").bool(*public);
        self.key("tparams").tparams(tparams, caps)?;
        self.tparams = tparams;
        self.key("caps").cap_params(caps)?;
        // Region parameters `<r: region>` (S6 R6, R-Home clause 6): `KW.FnDecl.regions`.
        let regions = (tparams.iter()).filter(|tp| tp.bound.sort == ParamSort::Region);
        self.key("regions").list(regions, |w, tp| {
            w.open('[');
            w.str(&tp.name);
            w.line_val(tp.span);
            w.close(']');
            Ok(())
        })?;
        // `KW.Param` has no line, so W-Type at a parameter written on its own line is reported at
        // the `fn`'s: a home written there (`P[_]`, R-Home clause 1) stays outside.
        fn writes_home(t: &Ty) -> bool {
            matches!(t, Ty::Named(_, Some(_), _)) || t.args().any(|(_, a)| writes_home(a))
        }
        let fn_line = self.sm.loc(*span).line;
        if let Some(p) =
            (params.iter()).find(|p| writes_home(&p.ty) && self.sm.loc(p.ty_span).line != fn_line)
        {
            self.reject("a home on a parameter written on its own line", p.ty_span)?;
        }
        // A home at the region an owner parameter binds (R-Home × R-Owner, S6 R6b × R6c): the
        // call's slot fixing by owner arguments (`owner_regions` before `home_fix`) is
        // integration's (R6d).
        fn homes_at(t: &Ty, rs: &[&str]) -> bool {
            matches!(t, Ty::Named(_, Some(r), _) if rs.contains(&r.as_str()))
                || t.args().any(|(_, a)| homes_at(a, rs))
        }
        let owner_params: Vec<&str> = (params.iter())
            .filter(|p| match &p.ty {
                Ty::Owner(..) => true,
                Ty::Borrow(_, t, _) => matches!(**t, Ty::Owner(..)),
                _ => false,
            })
            .map(|p| p.name.as_str())
            .collect();
        if !owner_params.is_empty()
            && (params.iter().map(|p| &p.ty).chain([ret])).any(|t| homes_at(t, &owner_params))
        {
            self.reject("a home at an owner parameter's region", *span)?;
        }
        if region_beside_borrow(self.prog, params, false) {
            self.reject(
                "a parameter naming a region beside a borrow (R-Spawn clause 15)",
                *span,
            )?;
        }
        self.key("params").params(params)?;
        self.key("ret").ty(ret, *ret_span)?;
        self.line("retLine", *ret_span);
        self.caps = caps;
        self.cap_uses = 0;
        self.installs = false;
        self.key("body").scoped(caps, |w| w.block(body))?;
        // A region parameter is a binder of the declaration's W-Name checks only: one a type or
        // capability of the function names needs R-Home's instantiation by region parameters
        // (clauses 4, 6), which `KW.check` does not transcribe.
        let caps_regions = caps.iter().filter_map(|c| c.region.as_ref());
        let named =
            |r: &String| self.regions_written.contains(r) || caps_regions.clone().any(|c| c == r);
        if let Some(tp) =
            (tparams.iter()).find(|tp| tp.bound.sort == ParamSort::Region && named(&tp.name))
        {
            self.reject("region parameter named in its function", tp.span)?;
        }
        // Under a bound that may migrate, a capability parameter may migrate the task at every
        // use, and R-Migrate's token check (not modelled) then sees what is live after it: a
        // second use of a capability parameter, or a handler the body installs. A `pub`
        // function's bound migrates only where it declares `migrates` (decision 140).
        if *public
            && (self.cap_uses > 1 || self.installs)
            && let Some(c) = (caps.iter()).find(|c| c.bound.opt_in.contains(&BoundOptIn::Migrates))
        {
            self.reject("`pub` fn whose bound needs R-Migrate", c.span)?;
        }
        self.line("line", *span);
        self.close('}');
        self.tparams = &[];
        self.in_main = false;
        self.owner_params.clear();
        Ok(())
    }

    /// A generic `fn`'s type parameters (`KW.TParam`), its region parameters skipped (`fn_decl`
    /// writes them): bounds `destr`, `copy`, `portable` and `drops {c, …}` (R-TypeBound clause 1);
    /// `fix`, `owned`, `reflect`, `canon`, defaults and a `drops` naming no capability parameter
    /// of the `fn` (W-Name, not transcribed) stay outside.
    fn tparams(&mut self, tps: &[TypeParam], caps: &[CapParam]) -> Res {
        for tp in TypeParam::types(tps) {
            let b = &tp.bound;
            let attrs = [
                (b.fix, "`fix` type parameter"),
                (b.owned, "`owned` bound"),
                (b.reflect.is_some(), "`reflect` bound"),
                (!b.canon.is_empty(), "`canon` bound"),
                (tp.default.is_some(), "type parameter default"),
            ];
            for (_, what) in attrs.iter().filter(|(on, _)| *on) {
                self.reject(what, tp.span)?;
            }
            // A `drops` capability of `Alloc` or `Free` frees a region (R-DropRow clause 14),
            // which the model does not transcribe.
            for (c, s) in b.drops.iter().flatten() {
                match caps.iter().find(|p| &p.name == c) {
                    None => self.reject("`drops` naming no capability parameter", *s)?,
                    Some(p) if allocator(&p.effect) => {
                        self.reject("`drops` naming an allocator capability", *s)?;
                    }
                    Some(_) => {}
                }
            }
        }
        self.list(TypeParam::types(tps), |w, tp| {
            w.tparam(tp);
            Ok(())
        })
    }

    /// A capability parameter's `alloc` may not be `tail` where its bound says so, or, but in
    /// `main` (the root's), where a capability supplied for it may refuse: a frame capability's
    /// `tail` is inferred into its bound and asked where it is supplied.
    fn push_caps(&mut self, caps: &[CapParam]) {
        let open = !self.in_main && self.refusing_alloc.is_some();
        let named =
            (caps.iter()).map(|c| (c.name.clone(), c.effect.clone(), open || bound_refuses(c)));
        self.cap_scope.extend(named);
    }

    /// `f` with `caps` in scope.
    fn scoped(&mut self, caps: &[CapParam], f: impl FnOnce(&mut Self) -> Res) -> Res {
        let mark = self.cap_scope.len();
        self.push_caps(caps);
        let r = f(self);
        self.cap_scope.truncate(mark);
        r
    }

    /// Capability parameters; an `Alloc[r]`/`Free[r]` writes the region it serves (S6 R6,
    /// `KW.CapParam.region`), and an effect argument stays outside.
    fn cap_params(&mut self, caps: &[CapParam]) -> Res {
        self.list(caps, |w, c| {
            let CapParam {
                name,
                effect,
                region,
                bound,
                span,
                binder: _,
                effect_args,
                reserve,
            } = c;
            if *reserve {
                w.reject("reserved capability parameter", *span)?;
            }
            if !effect_args.is_empty() {
                w.reject("generic capability parameter", *span)?;
            }
            w.binder(name, *span)?;
            w.open('{');
            w.field("name", name);
            w.key("effect").effect_name(effect, *span)?;
            w.key("bound").bound(bound, *span)?;
            w.line("line", *span);
            w.key("region");
            match region {
                Some(r) => w.str(r),
                None => w.null(),
            }
            w.close('}');
            Ok(())
        })
    }

    /// A declared bound (`KW.BoundDecl`) of the capability parameter at `cap`.
    fn bound(&mut self, b: &BoundDecl, cap: Span) -> Res {
        let BoundDecl {
            kinds,
            attrs,
            opt_in,
            row,
            inside,
            span,
        } = b;
        // The fragment has no `held` task, the one thing `inside` admits (R-Held clause 10).
        if !inside.is_empty() {
            self.reject("bound component `inside`", cap)?;
        }
        // The model's rows are effect names over its old root table: a ground atom (`halt`,
        // `diverge`, …) and the ground root rows it is checked against are not in it.
        // Nor are a wildcard's open names (`names any ground {…}`, decision 5680).
        let mut names = Vec::new();
        for a in row.iter().flatten() {
            match a {
                BoundRowAtom::Name(g) if crate::syntax::GroundAtom::from_name(g).is_some() => {
                    self.reject(format_args!("ground atom `{g}` in a bound row"), cap)?;
                }
                BoundRowAtom::Name(n) => names.push(n),
                BoundRowAtom::Rest { .. } => {
                    self.reject(format_args!("wildcard `{a}` in a bound row"), cap)?;
                }
            }
        }
        self.open('{');
        self.key("kinds").list(kinds, |w, (op, k)| {
            w.open('[');
            w.str(op);
            w.kind(*k);
            w.close(']');
            Ok(())
        })?;
        self.key("attrs").list(attrs, |w, a| {
            match a {
                BoundAttr::Portable => return w.reject("bound attribute `portable`", cap),
                BoundAttr::Unpinned => return w.reject("bound attribute `unpinned`", cap),
                _ => {}
            }
            w.str(match a {
                BoundAttr::Local => "local_",
                a => a.keyword(),
            });
            Ok(())
        })?;
        self.key("optIn");
        if opt_in.is_empty() {
            self.null();
        } else {
            self.list(opt_in, |w, o| {
                w.str(o.keyword());
                Ok(())
            })?;
        }
        self.key("row");
        match row {
            Some(_) => self.list(&names, |w, a| {
                w.str(a);
                Ok(())
            })?,
            None => self.null(),
        }
        match span {
            Some(s) => self.line("line", *s),
            None => self.key("line").null(),
        }
        self.close('}');
        Ok(())
    }

    /// `fn` and clause parameters, and handler fields (whose `mutable` `handler` writes).
    fn params(&mut self, ps: &[Param]) -> Res {
        self.list(ps, |w, p| {
            // `held` is an op parameter's only.
            let Param {
                name,
                ty,
                held: _,
                keep,
                group: _,
                mutable: _,
                out,
                span,
                ty_span,
            } = p;
            w.binder(name, *span)?;
            // R-Init's `&out` and R-HandOut's `keep` are not transcribed.
            if *out {
                w.reject("`&out` parameter", *ty_span)?;
            }
            if *keep {
                w.reject("`keep` parameter", *span)?;
            }
            w.open('{');
            w.field("name", name);
            w.key("ty").ty(ty, *ty_span)?;
            w.close('}');
            Ok(())
        })
    }
}
