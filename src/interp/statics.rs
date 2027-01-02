//! `static` storage (W-Static): each a raw allocation of one slot, zeros at first, never freed
//! or destroyed, which its `Ptr[foreign] T` names. So `raw` checks every access through one and
//! the data-race monitor orders them. An `extern static` is C's memory, an opaque address.

use super::*;
use crate::syntax::StaticStore;

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// Makes the process's statics before the entry starts, so their zeros happen before every
    /// thread; a thread's own are made at its first use.
    pub(super) fn make_statics(&mut self) -> R<()> {
        for x in &self.idx.program().externs {
            if let Some((s, t)) = x.as_static()
                && !s.thread
                && !s.external
            {
                self.make_static(x, t, None)?;
            }
        }
        Ok(())
    }

    /// The address of `static` `x`: what a use of its name is.
    pub(super) fn static_addr(&mut self, x: &'p ExternDecl) -> R<Value<'p>> {
        let externs = &self.idx.program().externs;
        if let Some(def) = x.defined_in(externs) {
            return self.static_addr(def);
        }
        let Some((s, t)) = x.as_static() else {
            return ill(format!("`{}` is no `static`", x.name));
        };
        let StaticStore {
            thread,
            external,
            sym: _,
        } = *s;
        if external {
            // An address of its own, as far from the next as any C object is long.
            let at = (self.idx.program().externs.iter())
                .position(|y| y.name == x.name)
                .unwrap_or_default();
            return Ok(ptr_to(FOREIGN_ALLOC, 1 << 62 | (at << 32)));
        }
        let thread = thread.then_some(self.thread);
        let a = match self.static_raws.get(&(x.name.as_str(), thread)) {
            Some(&a) => a,
            None => self.make_static(x, t, thread)?,
        };
        Ok(ptr_to(a, 0))
    }

    /// Whether raw allocation `a` is a `static`'s storage.
    pub(super) fn is_static_raw(&self, a: Id) -> bool {
        self.static_raws.values().any(|&b| a == b)
    }

    /// What the `static` stored as raw allocation `a` holds.
    pub(super) fn static_ty(&self, a: Id) -> Option<&'p Ty> {
        let (name, _) = (self.static_raws.iter()).find(|&(_, &b)| a == b)?.0;
        Some(self.idx.extern_decl(name)?.as_static()?.1)
    }

    fn make_static(&mut self, x: &'p ExternDecl, t: &'p Ty, thread: Option<Thread>) -> R<Id> {
        let region = match self.static_region {
            Some(r) => r,
            None => {
                let r = self.new_region(None);
                self.static_region = Some(r);
                r
            }
        };
        let (size, align) = self.ty_layout(t);
        let a = self.new_raw(region, 1, size)?;
        let at = align.max(1).next_power_of_two();
        let block = self.new_block(region, size, Over::Root(at))?;
        self.raw[a].storage = Some(self.lease((block, 0), (size, align))?);
        self.raw[a].align = align;
        let v = self.zeros(t)?;
        self.raw[a].set(0, Some(v));
        self.static_raws.insert((x.name.as_str(), thread), a);
        Ok(a)
    }

    /// The value all-zero bytes are at type `t`, one W-Static clause 1 admits.
    fn zeros(&mut self, t: &Ty) -> R<Value<'p>> {
        Ok(match t {
            Ty::Unit => Value::Unit,
            Ty::Int => Value::Int(0),
            Ty::Bool => Value::Bool(false),
            Ty::Char => Value::Char('\0'),
            Ty::Fixed(it) => Value::Fixed(*it, 0),
            Ty::Float(ft) => Value::Float(*ft, 0),
            Ty::Ptr(_, t) => {
                let (_, align) = self.ty_layout(t);
                ptr_to(NO_ALLOC, align.max(1))
            }
            Ty::Atomic(t) => {
                let v = self.zeros(t)?;
                self.new_atomic(v, t)?
            }
            Ty::Array(n, e) => {
                let store = object::Store::of(e);
                let elem = self.ty_layout(e);
                let n = n.known() as usize;
                if store == object::Store::Bytes {
                    self.pay_bytes(n)?;
                    let o = self.byte_array(vec![0; n], true);
                    self.within_memory()?;
                    return Ok(Value::Obj(o));
                }
                self.pay_bytes(SLOT_BYTES * n)?;
                let vals = (0..n).map(|_| self.zeros(e)).collect::<R<Vec<_>>>()?;
                self.array_obj(vals, (elem, store))?
            }
            Ty::Named(n, _, args) => {
                if let Some(s) = self.idx.struct_decl(n) {
                    let tys = self.idx.fields_at(n, args).unwrap_or_default();
                    let vals = tys.iter().map(|t| self.zeros(t)).collect::<R<Vec<_>>>()?;
                    let slots = (0..vals.len()).collect();
                    return Ok(Value::Obj(self.struct_obj(s, args.to_vec(), slots, vals)));
                }
                match self.idx.enum_decl(n).map(|e| (e, e.variants.first())) {
                    Some((e, Some(v))) if v.fields.is_empty() => {
                        Value::Obj(self.variant_obj(e, v, args.to_vec(), Vec::new()))
                    }
                    _ => return ill(format!("a `static` holds `{t}`, whose zeros are no value")),
                }
            }
            _ => return ill(format!("a `static` holds `{t}`, whose zeros are no value")),
        })
    }
}

fn ptr_to<'p>(alloc: Id, index: usize) -> Value<'p> {
    Value::Ptr {
        alloc,
        index,
        tag: 0,
        past: false,
        via: super::alias::UNKNOWN,
    }
}
