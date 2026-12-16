//! `const` evaluation under the compile-time root (R-Comptime), and freezing and thawing the
//! values it produces.

use super::*;

/// Runs `c`'s initialiser once under the compile-time root (systems.md §12.2, R-Comptime):
/// `Alloc`/`Free` over a region `ct` that ends with the run, `Panic` halting it; every choice
/// answers `false`. `idx` is the checked program's (its literal widths). Its value, or why there
/// is none (an abort reaching the root, which has no handler that aborts, is ill-formed) and the
/// span it stopped at; never `Stop::Pruned`, as the run has no sleep sets. Once `cancel` is set
/// the run stops within `POLL_FUEL` units, as out of fuel.
pub(crate) fn eval_const(
    idx: &Index<'_>,
    c: &ConstDecl,
    limits: Limits,
    cancel: Option<&std::sync::atomic::AtomicBool>,
) -> Result<Frozen, (Stop, Span)> {
    let prep = Prepared::new(idx, "main");
    let setup = Setup {
        comptime: true,
        cancel,
        ..Setup::made(&[])
    };
    let mut m = M::new(idx, &prep, limits, setup, c.body.span);
    m.new_region(None);
    let r = m.run_const(c);
    let r = m.frozen_report(r);
    let r = m.na_report(r);
    m.end_transition();
    let at = m.span;
    match r {
        Ok(Ok(v)) => m.freeze(&c.ty, &v).map_err(|stop| (stop, at)),
        Ok(Err(u)) => Err((Stop::IllFormed(u.name().to_string()), at)),
        Err(stop) => Err((stop, at)),
    }
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// Runs `c`'s initialiser under the compile-time root (`eval_const`), then sweeps `ct`,
    /// which ends with the run: a frozen value owns nothing there (W-Const clause 1).
    fn run_const(&mut self, c: &'p ConstDecl) -> R<Result<Value<'p>, Box<Unwind<'p>>>> {
        let ct = self.new_region(None);
        let mut env: Env<'p> = None;
        for cp in &c.caps {
            let Some(r) = prelude::comptime_root(&cp.effect) else {
                return ill(format!(
                    "the compile-time root supplies no `{}` for `{}`",
                    cp.effect, c.name
                ));
            };
            let id = self.install_root(r, Vec::new(), ct);
            env = bind(&env, &cp.name, Bind::Cap(id));
        }
        let start = self.enter_fn(&c.name, Vec::new(), None, &c.body, env, false, None, None);
        let r = self.drive(start, |_, _| {})?;
        if r.is_ok() {
            self.sweep(ct, "`ct`", &HashSet::new())?;
        }
        Ok(r)
    }

    /// `v`, of type `ty`, as a frozen value (W-Const clause 1). A byte view's bytes are read as a
    /// byte built-in reads them, under its monitors; a byte array's are its store's.
    fn freeze(&mut self, ty: &Ty, v: &Value<'p>) -> R<Frozen> {
        Ok(match (ty, v) {
            (_, Value::Unit) => Frozen::Unit,
            (_, Value::Bool(b)) => Frozen::Bool(*b),
            (_, Value::Char(c)) => Frozen::Char(*c),
            (_, Value::Int(n)) => Frozen::Int(i128::from(*n)),
            (_, Value::Fixed(_, n)) => Frozen::Int(*n),
            (_, Value::Float(_, b)) => Frozen::Float(*b),
            (_, Value::Str(s)) => Frozen::Str(s.to_string()),
            (Ty::Borrow(..), Value::Ref(p, a)) => {
                let (src, off, n) = self.span_of(p, *a)?;
                Frozen::View(self.read_span(src, off, n)?)
            }
            (_, Value::Obj(o)) => {
                let o = *o;
                let (fields, variant): (Vec<Ty>, _) = match (self.objs[o].kind, ty) {
                    (ObjKind::Array(_, _, Store::Bytes), _) => {
                        return Ok(Frozen::Bytes(self.objs[o].bytes.clone()));
                    }
                    (ObjKind::Array(..), Ty::Array(_, t)) => {
                        (vec![(**t).clone(); self.objs[o].arity()], None)
                    }
                    (ObjKind::Struct(s), Ty::Named(_, _, targs)) => {
                        let sub = subst_for(&s.tparams, targs);
                        (s.fields.iter().map(|f| f.ty.subst_ty(&sub)).collect(), None)
                    }
                    (ObjKind::Variant(e, var), Ty::Named(_, _, targs)) => {
                        let sub = subst_for(&e.tparams, targs);
                        let ts = var.fields.iter().map(|(t, _)| t.subst_ty(&sub)).collect();
                        (ts, Some(var.name.clone()))
                    }
                    _ => return ill(format!("a `{}` object of type `{ty}`", self.ty(o))),
                };
                let mut fs = Vec::with_capacity(fields.len());
                for (i, t) in fields.iter().enumerate() {
                    let Some(v) = self.objs[o].fields.get(i).cloned().flatten() else {
                        return ill("a field without a value");
                    };
                    fs.push(self.freeze(t, &v)?);
                }
                match (ty, variant) {
                    (Ty::Array(..), _) => Frozen::Array(fs),
                    (_, Some(name)) => Frozen::Variant(name, fs),
                    (_, None) => Frozen::Struct(fs),
                }
            }
            _ => return ill(format!("a `{ty}` value is not frozen")),
        })
    }

    /// A fresh copy of frozen value `v` of type `ty`: a `const`'s use.
    pub(super) fn thaw(&mut self, ty: &Ty, v: &Frozen) -> R<Value<'p>> {
        Ok(match (ty, v) {
            (_, Frozen::Unit) => Value::Unit,
            (_, Frozen::Bool(b)) => Value::Bool(*b),
            (_, Frozen::Char(c)) => Value::Char(*c),
            (Ty::Fixed(it), Frozen::Int(n)) => Value::Fixed(*it, *n),
            (Ty::Float(ft), Frozen::Float(b)) => Value::Float(*ft, *b),
            (_, Frozen::Int(n)) => Value::Int(*n as i64),
            (_, Frozen::Str(s)) => Value::Str(s.as_str().into()),
            (_, Frozen::Bytes(b)) => {
                self.pay_bytes(b.len())?;
                Value::Obj(self.byte_array(b.clone(), true))
            }
            (_, Frozen::View(b)) => self.static_bytes(b),
            (Ty::Array(_, t), Frozen::Array(vs)) => {
                let mut vals = Vec::with_capacity(vs.len());
                for v in vs {
                    vals.push(self.thaw(t, v)?);
                }
                let store = Store::of(t);
                self.array_obj(vals, (self.ty_layout(t), store))?
            }
            (Ty::Named(n, _, targs), Frozen::Struct(fs)) => {
                let Some(s) = self.idx.struct_decl(n) else {
                    return ill(format!("no struct `{}`", n.as_str()));
                };
                let sub = subst_for(&s.tparams, targs);
                let mut vals = Vec::with_capacity(fs.len());
                for (f, v) in s.fields.iter().zip(fs) {
                    vals.push(self.thaw(&f.ty.subst_ty(&sub), v)?);
                }
                let slots: Rc<[usize]> = (0..vals.len()).collect();
                Value::Obj(self.struct_obj(s, targs.clone(), slots, vals))
            }
            (Ty::Named(n, _, targs), Frozen::Variant(name, ps)) => {
                let Some((e, var)) = self.idx.variant(name) else {
                    return ill(format!("no variant `{name}` of `{}`", n.as_str()));
                };
                let sub = subst_for(&e.tparams, targs);
                let mut vals = Vec::with_capacity(ps.len());
                for ((t, _), v) in var.fields.iter().zip(ps) {
                    vals.push(self.thaw(&t.subst_ty(&sub), v)?);
                }
                Value::Obj(self.variant_obj(e, var, targs.clone(), vals))
            }
            _ => return ill(format!("a frozen value does not fit `{ty}`")),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicBool;

    /// A cancellable evaluation holds `POLL_FUEL` units in hand and reads its `cancel` where it
    /// refills: `spin(20000)`, some 180,000 units, gives its value uncancelled, stops at its
    /// limit when given 100,000 units, hand and reserve together, and once cancelled stops at
    /// its first refill, as out of fuel, before it completes (decision 12543). The count of fuel
    /// decides, never the clock.
    #[test]
    fn a_cancelled_evaluation_stops_at_its_first_refill() {
        let src = "fn spin(k: Int) -> Int {\n    let n = 0;\n    loop { if n < k { n = n +% 1 } else { break } };\n    n\n}\nconst N: Int = spin(20000);\nfn main() -> Int { N }\n";
        let an = crate::Analysis::new("spin.w", src);
        let idx = an.accepted().expect("the program is accepted");
        let c = &an.program().expect("a program").consts[0];
        let eval = |fuel: u64, cancel: bool| {
            let flag = AtomicBool::new(cancel);
            let limits = Limits {
                fuel,
                ..Limits::DEFAULT
            };
            eval_const(&idx, c, limits, Some(&flag)).map_err(|(stop, _)| stop)
        };
        assert!(matches!(eval(1_000_000, false), Ok(Frozen::Int(20000))));
        assert!(matches!(
            eval(100_000, false),
            Err(Stop::Limit(Limit::Fuel))
        ));
        assert!(matches!(
            eval(1_000_000, true),
            Err(Stop::Limit(Limit::Fuel))
        ));
    }
}
