//! Closure literals: environments, the closure functions, and their instances per call.

use super::*;
use crate::syntax::{ExprId, Moved};

/// A closure literal built per direct call (`LowerCtx::closure_templates`): where it was made,
/// its shape, the function its value names (a stub, or its function under the root's
/// handlers), and the lowering epoch it was made at (`LowerCtx::specialises`).
pub(super) struct ClosureTemplate<'p> {
    pub(super) site: ClosureSite<'p>,
    pub(super) shape: ClosureShape<'p>,
    pub(super) func: String,
    pub(super) epoch: usize,
    /// The literal, for a template built per direct call (`LowerCtx::specialises`).
    pub(super) expr: Option<ExprId>,
}

/// What decides a templated literal's function and environment layout besides the
/// capabilities a call supplies: the lowering context it is made in (`FnBuilder::tmpl_scope`),
/// the literal itself, the bindings in scope (`vars` by name and region-erased type, `caps` and
/// `frees` by name: a guard block lowered at two abort points sees different ones), and, of the
/// callbacks in scope its body names, the literal each is specialised to (`mentioned`, by name
/// and function), since its body calls those directly. Two lowerings of one literal with one
/// key share a template, so a recursion handing a fresh literal to its own function reaches an
/// instance already made (decision 1780).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct TemplateKey {
    scope: String,
    expr: ExprId,
    vars: Vec<(String, Ty)>,
    caps: Vec<String>,
    frees: Vec<String>,
    pools: Vec<String>,
    mentioned: Vec<(String, String)>,
}

/// The bindings a closure or `with` body reaches from the code that made it (`visible`).
#[derive(Clone)]
pub(super) struct Visible {
    pub(super) vars: Vec<(String, VarBinding)>,
    pub(super) caps: Vec<(Rc<str>, CapBinding)>,
    /// Each other region's `Free`: the capability and its pointer where the body is made.
    pub(super) frees: Vec<(String, CapId, Operand)>,
    /// Every pool in scope, by region, and its place where the body is made, whose address the
    /// body is passed: a place names a local of the code that made it, which the body's
    /// function does not have (a pool passed for a region parameter read through the body's own
    /// local of that number crashed `-O2`, decision 7310).
    pub(super) pools: Vec<(String, Place)>,
}

impl<'a, 'p> LowerCtx<'a, 'p> {
    /// Closure literal `t`'s function with capability parameters `caps`, made at a call of it:
    /// its function under the root's handlers where that runs as each is supplied and no
    /// `shield` covers a capability it reaches (`shielded`, as `build_closure_fn` takes it).
    pub(super) fn instantiate_closure(
        &mut self,
        t: usize,
        caps: &[CapId],
        shielded: &[usize],
    ) -> Res<String> {
        if let Some((rooted, bound)) = self.rooted_closures.get(&t)
            && shielded.is_empty()
            && runs_as_supplied(bound, caps)
        {
            return Ok(rooted.clone());
        }
        let key = (t, caps.to_vec(), shielded.to_vec());
        if let Some(sym) = self.closure_insts.get(&key) {
            return Ok(sym.clone());
        }
        let sym = self.fresh_sym("clos_fn");
        self.closure_insts.insert(key, sym.clone());
        let ClosureTemplate { site, shape, .. } = &self.closure_templates[t];
        let (site, shape) = (site.clone(), shape.clone());
        self.build_closure_fn(&site, &shape, &sym, Some(caps), shielded)?;
        Ok(sym)
    }

    /// The captured capabilities (by index) of closure literal function `func` whose handler
    /// suspends: those a `shield` around a call of it decides how it runs.
    pub(super) fn suspending_captures(&self, func: &str) -> Vec<usize> {
        let t = (self.closure_lits.get(func)).or_else(|| self.closure_sources.get(func));
        t.map_or_else(Vec::new, |&t| {
            let site = &self.closure_templates[t].site;
            capture_shields(site, self)
                .into_iter()
                .map(|(i, _)| i)
                .collect()
        })
    }

    /// A callback parameter of an instance specialised to the closure literal `func`: one that
    /// may suspend, or one built per direct call from its template; `shielded` its suspending
    /// captures a `shield` covers where it was passed.
    pub(super) fn closure_info(&self, func: String, shielded: &[usize]) -> ClosureInfo {
        let template = self.closure_lits.get(&func).copied();
        ClosureInfo {
            suspends: template.is_none() || self.may_step_fn(&func),
            template,
            env_local: None,
            shields: (self.suspending_captures(&func).into_iter())
                .map(|i| (i, shielded.contains(&i)))
                .collect(),
            func,
        }
    }

    /// The plain function a foreign frame calls for closure literal function `func` (of type
    /// `ty`), which may step: one call of `func`, its value or unwind returned. When `func`
    /// steps, the frame pass drives that call in a frame of the entry's own (`FnRoles::FOREIGN`,
    /// `frame::drive_foreign_calls`) instead of making the entry a step function.
    fn foreign_entry(&mut self, func: &str, ty: &Ty, span: Span) -> Res<String> {
        if let Some(sym) = self.foreign_entries.get(func) {
            return Ok(sym.clone());
        }
        let Ty::Fn(fty) = ty else {
            return Err(Outside::at(format!("a callback of type `{ty}`"), span));
        };
        let ret = self.mir_ty(&fty.ret, span)?;
        let mut params = vec![MirTy::Ptr];
        for p in &fty.params {
            params.push(self.mir_ty(p, span)?);
        }
        let sym = self.fresh_sym("foreign_entry");
        self.foreign_entries.insert(func.to_string(), sym.clone());
        self.mark_fn(&sym, FnRoles::FOREIGN | FnRoles::ESCAPED);
        let mut fb = FnBuilder::new(self, sym.clone(), ret, FnShape::Fallible);
        fb.at = span;
        let args = (params.into_iter())
            .map(|t| Operand::local(fb.add_param(t), t))
            .collect();
        let (dst, unw) = fb.call_fallible(ret, Callee::Fn(func.to_string()), args);
        let (err, ok) = (fb.new_block(), fb.new_block());
        fb.branch_cold(Operand::local(unw, MirTy::Ptr), err, ok);
        fb.cur = Some(err);
        fb.emit_return_err(Operand::local(unw, MirTy::Ptr));
        fb.cur = Some(ok);
        fb.emit_return_ok(Operand::local(dst, ret));
        let f = fb.finish();
        self.push_fn(f);
        Ok(sym)
    }
}

/// Per captured capability of `site` whose handler suspends, its index and whether a `shield`
/// lies between its `with` and the literal.
fn capture_shields(site: &ClosureSite<'_>, cx: &LowerCtx<'_, '_>) -> Vec<(usize, bool)> {
    (site.vis.caps.iter().enumerate())
        .filter(|(_, (_, cb))| cx.cap_suspends(&cb.id))
        .map(|(i, (_, cb))| (i, cb.shielded))
        .collect()
}

/// The effects of capability parameters `cps` under the type substitution `sub`, by name and
/// sorted: equal for a callback type and every closure a value of it may hold, since a
/// function type's row is part of its type.
pub(super) fn effect_names(
    idx: &Index<'_>,
    cps: &[crate::syntax::CapParam],
    sub: &[(String, Ty)],
) -> Vec<String> {
    let mut names: Vec<String> = (cps.iter())
        .map(|cp| EffectKey::param(idx, cp, sub).name().to_string())
        .collect();
    names.sort_unstable();
    names
}

/// Whether a closure function that bound its capability parameters to `bound` runs as `caps`,
/// supplied at a call, would: a root effect's is the root's handler, an allocator's the root's,
/// an arena's or a pool's (through the pointer passed) as bound, and a user handler is bound
/// itself.
pub(super) fn runs_as_supplied(bound: &[CapId], caps: &[CapId]) -> bool {
    (bound.iter().zip(caps)).all(|(b, c)| match (b, c) {
        (CapId::Root(RootEffect::Alloc | RootEffect::Free), CapId::Root(_)) => true,
        (CapId::ArenaAlloc(_), CapId::ArenaAlloc(_)) => true,
        (CapId::PoolAlloc(_), CapId::PoolAlloc(_)) => true,
        (CapId::ArenaFree(_), CapId::ArenaAlloc(_) | CapId::ArenaFree(_)) => true,
        (b, c) => b == c,
    })
}

impl<'c, 'a, 'p> FnBuilder<'c, 'a, 'p> {
    /// Closure literal `move(moves) |params| -> ret { body }` (expression `id`) made here: its
    /// value and what a call of it needs. A `move(…)` list moves each listed value into the
    /// environment, which `task(f)` copies into the task's frame (R-Held clause 4).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_closure_lit(
        &mut self,
        id: ExprId,
        clos_caps: &'p [crate::syntax::CapParam],
        params: &'p [Param],
        ret: &'p Ty,
        body: &'p Block,
        moves: &'p [Moved],
        span: Span,
    ) -> Res<(Operand, ClosureInfo)> {
        let ps: Vec<(String, Ty, Span)> = (params.iter())
            .map(|p| (p.name.clone(), p.ty.clone(), p.ty_span))
            .collect();
        // A capability parameter a handler other than the root's may serve has a static identity
        // only at a call: the literal is built per direct call. Its value is a stub no call may
        // reach, or, without a parameter of a declared effect, its function under the root's
        // handlers (an allocator's: its region's), which a call supplying them reaches.
        let mut templated = false;
        let mut declared = false;
        for cp in clos_caps {
            if self.cx.idx.role(&cp.effect).allocator() {
                templated = true;
                continue;
            }
            match EffectKey::param(self.cx.idx, cp, &self.ty_subst) {
                EffectKey::Decl(..) => (templated, declared) = (true, true),
                EffectKey::Root(e) => templated |= !e.root_only(),
            }
        }
        let (fn_sym, env_ptr, env_local, template, shields) = if templated {
            if !moves.is_empty() {
                // `task(f)` takes no literal with capability parameters.
                return Err(Outside::at(
                    "a `move(…)` list on a closure literal with capability parameters",
                    span,
                ));
            }
            let key = self.template_key(id, body);
            let found = self.cx.template_keys.get(&key).copied();
            let env = found.map(|t| self.cx.closure_templates[t].site.env_sname);
            let (site, env_ptr, env_local) = self.capture_closure_env(body, &[], span, env)?;
            let (t, func) = match found {
                Some(t) => (t, self.cx.closure_templates[t].func.clone()),
                None => {
                    let shape = ClosureShape {
                        clos_caps,
                        params: ps,
                        ret: ret.clone(),
                        code: ClosureCode::Body(body),
                        par_branch: false,
                        span,
                    };
                    // Pushed, and its function named, first: the function's body may hold
                    // literals of its own, and may reach this literal again through an instance
                    // it calls, which then reads this template (decision 1846).
                    let t = self.cx.closure_templates.len();
                    let func = if declared {
                        let stub = self.closure_stub(&site, &shape)?;
                        self.cx.mark_fn(&stub, FnRoles::STUB);
                        stub
                    } else {
                        self.cx.fresh_sym("clos_fn")
                    };
                    self.cx.template_keys.insert(key, t);
                    let epoch = self.cx.lowering_epoch;
                    (self.cx.closure_templates).push(ClosureTemplate {
                        site: site.clone(),
                        shape: shape.clone(),
                        func: func.clone(),
                        epoch,
                        expr: Some(id),
                    });
                    self.cx.closure_lits.insert(func.clone(), t);
                    if !declared {
                        let bound = self.cx.build_closure_fn(&site, &shape, &func, None, &[])?;
                        self.cx.rooted_closures.insert(t, (func.clone(), bound));
                    }
                    (t, func)
                }
            };
            let shields = capture_shields(&site, self.cx);
            (func, env_ptr, env_local, Some(t), shields)
        } else {
            let (f, e, l) = self.lower_closure_fn(clos_caps, &ps, ret, body, moves, false, span)?;
            let site = &self.cx.closure_templates[self.cx.closure_sources[&f]].site;
            let shields = capture_shields(site, self.cx);
            (f, e, l, None, shields)
        };
        let clos_loc = self.temp_local(
            MirTy::Struct(LayoutId::CLOSURE),
            Rvalue::Closure {
                func: fn_sym.clone(),
                env: env_ptr,
            },
        );
        Ok((
            Operand::local(clos_loc, MirTy::Struct(LayoutId::CLOSURE)),
            ClosureInfo {
                suspends: self.cx.may_step_fn(&fn_sym),
                func: fn_sym,
                env_local: Some(env_local),
                template,
                shields,
            },
        ))
    }

    /// Hands closure value `clos` to a binding that holds it without its literal (an
    /// unspecialised callback parameter, a callback's argument), so it may reach an indirect
    /// call there.
    pub(super) fn hand_off(&mut self, clos: Option<ClosureInfo>) {
        if let Some(c) = clos {
            self.cx.mark_fn(&c.func, FnRoles::ESCAPED);
        }
    }

    /// Closure value `op` (of literal `clos`, type `ty`) handed to a foreign frame: an extern's
    /// body calls it indirectly as a function that returns, since nothing a callback runs
    /// suspends past the foreign frame (R-FFI-Unwind clause 1). A literal whose function may
    /// step is handed as its `foreign_entry` over the same environment, never as the step
    /// function itself, which a call through the value would run on its environment as its
    /// frame.
    pub(super) fn foreign_callback(
        &mut self,
        clos: ClosureInfo,
        op: Operand,
        ty: &Ty,
        span: Span,
    ) -> Res<Operand> {
        if clos.template.is_some() || !self.cx.may_step_fn(&clos.func) {
            self.hand_off(Some(clos));
            return Ok(op);
        }
        let env = self.closure_env(&clos, op)?;
        let func = self.cx.foreign_entry(&clos.func, ty, span)?;
        let v = self.temp_local(
            MirTy::Struct(LayoutId::CLOSURE),
            Rvalue::Closure { func, env },
        );
        Ok(Operand::local(v, MirTy::Struct(LayoutId::CLOSURE)))
    }

    /// The closure of the innermost binding in scope that holds literal `func`.
    fn closure_binding(&self, func: &str) -> Option<&ClosureInfo> {
        (self.scopes.iter().rev().flat_map(|s| s.iter().rev()))
            .find_map(|(_, vb)| vb.closure.as_ref().filter(|c| c.func == func))
    }

    /// Closure value `c` of a `shield`'s body, where the `shield` has ended: a binding's in
    /// scope here is as it was before the `shield`; a literal made inside it has each suspending
    /// capture covered as that capability is here (core.md `shield` clause 3).
    pub(super) fn closure_past_shield(&self, mut c: ClosureInfo) -> ClosureInfo {
        if let Some(b) = self.closure_binding(&c.func) {
            return b.clone();
        }
        let src = (c.template).or_else(|| self.cx.closure_sources.get(&c.func).copied());
        if let Some(t) = src {
            let caps = &self.cx.closure_templates[t].site.vis.caps;
            for (k, s) in &mut c.shields {
                if let Some(b) = self.lookup_cap(&caps[*k].0) {
                    *s = b.shielded;
                }
            }
        }
        c
    }

    /// Closure value `c` of a `with` body (lowered as its own function) that the body reached
    /// through a binding of this function's, here, where the `with` has ended: that binding's.
    pub(super) fn closure_past_with(&self, c: ClosureInfo, span: Span) -> Res<ClosureInfo> {
        match self.closure_binding(&c.func) {
            Some(b) => Ok(b.clone()),
            None => Err(Outside::at(
                "a `with` body's closure value that no binding outside it holds",
                span,
            )),
        }
    }

    /// The function a direct call of closure `clos` here runs, supplied `caps` (of static
    /// identities `cap_ids`): the literal's function built for the capabilities it reaches that
    /// a `shield` lies between the `with` of and this call, its captures (`ClosureInfo::shields`)
    /// and the capabilities supplied, so a cancel of a suspension through them halts (core.md
    /// `shield` clause 3).
    pub(super) fn closure_call_fn(
        &mut self,
        clos: &ClosureInfo,
        caps: &[CapArg],
        cap_ids: &[CapId],
    ) -> Res<String> {
        let src = (clos.template).or_else(|| self.cx.closure_sources.get(&clos.func).copied());
        let mut shielded = clos.shielded();
        if let Some(t) = src {
            let n = self.cx.closure_templates[t].site.vis.caps.len();
            let given = caps.iter().enumerate();
            shielded.extend(
                given
                    .filter(|(_, c)| self.cap_arg_shielded(c))
                    .map(|(j, _)| n + j),
            );
        }
        match (clos.template, src) {
            (Some(t), _) => self.cx.instantiate_closure(t, cap_ids, &shielded),
            (None, Some(t)) if !shielded.is_empty() => {
                self.cx.instantiate_closure(t, cap_ids, &shielded)
            }
            _ => Ok(clos.func.clone()),
        }
    }

    /// The function a templated closure literal's value names: its signature, and a halt no
    /// call reaches (the lowering rejects an indirect call the value may reach).
    fn closure_stub(&mut self, site: &ClosureSite<'p>, shape: &ClosureShape<'p>) -> Res<String> {
        let sym = self.cx.fresh_sym("clos_stub");
        (self.cx.closure_envs).insert(sym.clone(), site.env_sname);
        let ret = self.subst_ty(&shape.ret);
        let ret_mty = self.cx.mir_ty(&ret, shape.span)?;
        let mut tys = vec![MirTy::Ptr; shape.clos_caps.len()];
        for (_, ty, span) in &shape.params {
            let t = self.subst_ty(ty);
            tys.push(self.cx.mir_ty(&t, *span)?);
        }
        let mut fb = FnBuilder::new(self.cx, sym.clone(), ret_mty, FnShape::Fallible);
        fb.at = self.at;
        fb.add_param(MirTy::Ptr);
        for t in tys {
            fb.add_param(t);
        }
        fb.terminate(Terminator::Halt(Operand::Str(
            "a closure with capability parameters called indirectly".into(),
        )));
        let f = fb.finish();
        self.cx.push_fn(f);
        Ok(sym)
    }

    /// A closure literal's function over an environment of this scope's places, holding the
    /// values `moves` lists; returns it, the environment's address and local. A `par` branch's
    /// (`par_branch`) may wait in `slot_next`. With guards in `moves`, or a value whose drop
    /// releases an arena, what a task cancelled before it starts runs, the guards and then the
    /// release of what they left, is a function over the same environment
    /// (`LowerCtx::task_starts`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_closure_fn(
        &mut self,
        clos_caps: &'p [crate::syntax::CapParam],
        params: &[(String, Ty, Span)],
        ret: &Ty,
        body: &'p Block,
        moves: &'p [Moved],
        par_branch: bool,
        span: Span,
    ) -> Res<(String, Operand, LocalId)> {
        let (site, env_ptr, env_local) = self.capture_closure_env(body, moves, span, None)?;
        let fn_sym = self.cx.fresh_sym("clos_fn");
        let shape = ClosureShape {
            clos_caps,
            params: params.to_vec(),
            ret: ret.clone(),
            code: ClosureCode::Body(body),
            par_branch,
            span,
        };
        self.cx
            .build_closure_fn(&site, &shape, &fn_sym, None, &[])?;
        let t = self.cx.closure_templates.len();
        (self.cx.closure_templates).push(ClosureTemplate {
            site: site.clone(),
            shape,
            func: fn_sym.clone(),
            epoch: self.cx.lowering_epoch,
            expr: None,
        });
        self.cx.closure_sources.insert(fn_sym.clone(), t);
        if moves.iter().any(|m| m.guard.is_some()) || !site.owned.is_empty() {
            let start = self.cx.fresh_sym("clos_start");
            let shape = ClosureShape {
                clos_caps: &[],
                params: Vec::new(),
                ret: Ty::Unit,
                code: ClosureCode::StartGuards(moves),
                par_branch: false,
                span,
            };
            self.cx.build_closure_fn(&site, &shape, &start, None, &[])?;
            self.cx.task_starts.insert(fn_sym.clone(), start);
        }
        Ok((fn_sym, env_ptr, env_local))
    }

    /// The key of a templated literal `body` (expression `id`) made here (`TemplateKey`): the
    /// callbacks whose calls its function makes directly are the bindings specialised to a
    /// literal that may suspend or is built per direct call (`bind_by_ref`) that `body` names.
    fn template_key(&self, id: ExprId, body: &'p Block) -> TemplateKey {
        let mut names: HashSet<&str> = HashSet::new();
        crate::check::walk_block(body, &mut |e| match &e.kind {
            ExprKind::Var(x) | ExprKind::Call { callee: x, .. } => {
                names.insert(x.as_str());
            }
            _ => {}
        });
        let vis = self.visible_to(body, &[]);
        let mut mentioned = Vec::new();
        for (n, vb) in &vis.vars {
            if let Some(c) = &vb.closure
                && (c.suspends || c.template.is_some())
                && names.contains(n.as_str())
            {
                mentioned.push((n.clone(), c.func.clone()));
            }
        }
        TemplateKey {
            scope: self.tmpl_scope.clone(),
            expr: id,
            vars: (vis.vars.iter())
                .map(|(n, vb)| (n.clone(), vb.ty.erase_regions()))
                .collect(),
            caps: vis.caps.iter().map(|(n, _)| n.to_string()).collect(),
            frees: vis.frees.iter().map(|(r, _, _)| r.clone()).collect(),
            pools: vis.pools.iter().map(|(r, _)| r.clone()).collect(),
            mentioned,
        }
    }

    /// The environment of a closure literal made here: a pointer to every binding `body` may
    /// reach (`visible_to`), capability and frame in scope, except that a `held` argument
    /// (`held_capture`) holds its `copy` variables' values, a closure-valued one's included
    /// (R-Held clause 4: the binding's frame may end before the task runs), and every literal
    /// the values its `move(…)` list (`moves`) moves out of their locals here. Its layout is
    /// `reuse`'s, a template's made here before with the same bindings in scope, else fresh.
    /// Returns what its function needs, the environment's address and local.
    fn capture_closure_env(
        &mut self,
        body: &Block,
        moves: &[Moved],
        span: Span,
        reuse: Option<LayoutId>,
    ) -> Res<(ClosureSite<'p>, Operand, LocalId)> {
        let held = self.held_capture == Some(body.id);
        let vis = self.visible_to(body, moves);
        let mut env_ops = self.visible_operands(&vis, true)?;
        let mut by_value = vec![false; vis.vars.len()];
        let mut left = Vec::new();
        let mut var_tys = vec![MirTy::Ptr; vis.vars.len()];
        for (i, (n, vb)) in vis.vars.iter().enumerate() {
            let moved = moves.iter().any(|m| m.name == *n);
            if !held && !moved {
                continue;
            }
            let ty = self.subst_ty(&vb.ty);
            let plain = vb.region_id.is_none() && vb.closure.is_none();
            if moved && !plain {
                return Err(Outside::at(
                    format!("a `move(…)` list moving `{n}`, an owner or closure"),
                    span,
                ));
            }
            let copied = vb.region_id.is_none() && self.cx.idx.is_copy_with(&ty, TParams::NONE);
            if moved || copied {
                var_tys[i] = self.cx.mir_ty(&ty, span)?;
                let place = self.var_place(vb)?;
                // A move leaves the local as any other does: its scope's end releases nothing.
                if moved && self.cx.has_arena_owner(&ty) {
                    left.push(place.clone());
                }
                env_ops[i] = Operand::Place(place);
                by_value[i] = true;
            }
        }
        let mut owned = Vec::new();
        for m in moves {
            let of = |(n, _): &(String, VarBinding)| *n == m.name;
            if let Some(i) = vis.vars.iter().position(of)
                && self.cx.drops_arena(&self.subst_ty(&vis.vars[i].1.ty))
            {
                owned.push(i);
            }
        }
        let mut env_fields: Vec<MirTy> = var_tys;
        env_fields.extend(std::iter::repeat_n(
            MirTy::Ptr,
            vis.caps.len() + vis.frees.len() + vis.pools.len(),
        ));
        if let Some((lid, _, _, _)) = &self.clause_self {
            env_fields.push(MirTy::Ptr);
            env_ops.push(Operand::local(*lid, MirTy::Ptr));
        }
        if let Some((lid, _, _, _)) = &self.drop_self {
            env_fields.push(MirTy::Ptr);
            env_ops.push(Operand::local(*lid, MirTy::Ptr));
        }
        let env_sname = match reuse {
            Some(env) => env,
            None => {
                let name = self.cx.fresh_sym("clos_env");
                self.cx.layouts.add_struct(name, env_fields)
            }
        };
        let env_mty = MirTy::Struct(env_sname);
        let env_local = self.temp_local(env_mty, Rvalue::Aggregate(env_ops));
        for place in left {
            let mty = place.ty;
            self.assign(place, Rvalue::ZeroInit(mty));
        }
        let env_ptr = self.addr_of_place(Place::local(env_local, env_mty));
        let first_pool = vis.vars.len() + vis.caps.len() + vis.frees.len();
        for (i, (r, _)) in vis.pools.iter().enumerate() {
            let word = Place::local(env_local, env_mty)
                .project(PlaceElem::Field(first_pool + i, MirTy::Ptr));
            self.pool_envs.push((r.clone(), word));
        }
        let site = ClosureSite {
            env_sname,
            vis,
            by_value,
            owned,
            clause_self: (self.clause_self.as_ref())
                .map(|(_, sname, hdecl, ans)| (*sname, *hdecl, *ans)),
            drive_site: self.drive_site.clone(),
            drop_self: (self.drop_self.as_ref())
                .map(|(_, sdecl, stargs, home)| (*sdecl, stargs.clone(), home.clone())),
            ty_subst: self.ty_subst.clone(),
            refl: self.refl.clone(),
            reg_subst: self.reg_subst.clone(),
            checker_regions: self.checker_regions.clone(),
        };
        Ok((site, env_ptr, env_local))
    }

    /// Literal `c`, a perform's `held` argument, waits for the arguments after it as any operand
    /// does (`hold_operand`): an exit or unwind out of one of them drops what its `move(…)` list
    /// moved in, the last listed first.
    pub(super) fn hold_captures(&mut self, c: &ClosureInfo) {
        let (Some(env), Some(&t)) = (c.env_local, self.cx.closure_sources.get(&c.func)) else {
            return;
        };
        let site = &self.cx.closure_templates[t].site;
        let MirTy::Struct(sname) = self.locals[env.0 as usize] else {
            return;
        };
        let tys = self.cx.layouts[sname].fields();
        let held: Vec<(Place, Ty)> = (site.owned.iter().rev())
            .map(|&i| {
                let at = Place::local(env, MirTy::Struct(sname));
                (
                    at.project(PlaceElem::Field(i, tys[i])),
                    self.subst_ty(&site.vis.vars[i].1.ty),
                )
            })
            .collect();
        self.hold_places(held);
    }

    /// What a closure or `with` body made here reaches: the innermost binding of each visible
    /// name, every capability binding, the `Free` capabilities of other regions, and the pools.
    pub(super) fn visible(&self) -> Visible {
        self.visible_where(|_, _| true)
    }

    /// `visible` for a closure literal of body `body` and `move(…)` list `moves`: of the
    /// variables, those the body or the list may name, and every region owner and struct
    /// holding its home's owner, which the body may reach by region rather than by
    /// name. The names are every identifier in the body's tree (`ident_tokens`), a superset of
    /// those it names, so a literal's environment grows with what it uses, not with every
    /// binding in scope (`n` literals in one scope made `n²` captures).
    fn visible_to(&self, body: &Block, moves: &[Moved]) -> Visible {
        let text = format!("{body:?}");
        let mut names = ident_tokens(&text);
        names.extend(moves.iter().map(|m| m.name.as_str()));
        self.visible_where(|n, vb| {
            names.contains(n) || vb.region_id.is_some() || self.holds_home_owner(&vb.ty)
        })
    }

    /// `visible` with only the variables `keep` accepts: the innermost binding of each name,
    /// in the order the names were first bound.
    fn visible_where(&self, keep: impl Fn(&str, &VarBinding) -> bool) -> Visible {
        let mut at: HashMap<&str, usize> = HashMap::new();
        let mut inner: Vec<(&str, &VarBinding)> = Vec::new();
        for (n, vb) in self.scopes.iter().flatten() {
            match at.get(n.as_str()) {
                Some(&i) => inner[i].1 = vb,
                None if keep(n, vb) => {
                    at.insert(n, inner.len());
                    inner.push((n, vb));
                }
                None => {}
            }
        }
        let vars = (inner.into_iter())
            .map(|(n, vb)| (n.to_string(), vb.clone()))
            .collect();
        // By region, so two lowerings with one `TemplateKey` lay their environments out alike.
        let mut pools: Vec<(String, Place)> = (self.pool_places.iter())
            .map(|(r, p)| (r.clone(), p.clone()))
            .collect();
        pools.sort_by(|a, b| a.0.cmp(&b.0));
        Visible {
            vars,
            caps: self.cap_scopes.iter().flatten().cloned().collect(),
            frees: (self.extra_free_caps.iter())
                .map(|(r, (cid, op))| (r.clone(), cid.clone(), op.clone()))
                .collect(),
            pools,
        }
    }

    /// The pointers that pass `vis` on, in its order: each variable's address, each capability,
    /// each `Free`, each pool's address. A pruned capability (`CapBinding::pruned`) takes a null
    /// word where `pruned` (a closure environment's layout keeps one per capability in scope),
    /// else none.
    pub(super) fn visible_operands(&mut self, vis: &Visible, pruned: bool) -> Res<Vec<Operand>> {
        let mut ops =
            Vec::with_capacity(vis.vars.len() + vis.caps.len() + vis.frees.len() + vis.pools.len());
        for (_, vb) in &vis.vars {
            let p = self.var_place(vb)?;
            ops.push(self.addr_of_place(p));
        }
        let caps = vis.caps.iter().filter(|(_, cb)| pruned || !cb.pruned);
        ops.extend(caps.map(|(_, cb)| cb.ptr.clone()));
        ops.extend(vis.frees.iter().map(|(_, _, op)| op.clone()));
        for (_, p) in &vis.pools {
            ops.push(self.addr_of_place(p.clone()));
        }
        Ok(ops)
    }
}

/// Every maximal run of identifier characters in `text` (a node's `Debug` rendering).
pub(super) fn ident_tokens(text: &str) -> HashSet<&str> {
    (text.split(|c: char| !(c.is_alphanumeric() || c == '_')))
        .filter(|t| !t.is_empty())
        .collect()
}
