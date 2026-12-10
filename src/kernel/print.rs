//! The writer's JSON primitives, the encoding of the model's syntax that Lean's derived
//! `FromJson` reads: what every declaration, type and expression is written with.

use std::fmt::Write as _;

use super::{Res, W};
use crate::syntax::{FileId, Kind, Span};

impl<'p> W<'p> {
    /// A comma before every value except the first of an object or array and a key's value.
    fn sep(&mut self) {
        if !matches!(self.out.chars().last(), None | Some('{' | '[' | ':')) {
            self.out.push(',');
        }
    }

    pub(super) fn key(&mut self, k: &str) -> &mut Self {
        self.sep();
        self.out.push('"');
        self.out.push_str(k);
        self.out.push_str("\":");
        self
    }

    pub(super) fn str(&mut self, s: &str) {
        self.sep();
        crate::json::write_escaped_str(&mut self.out, s);
    }

    pub(super) fn num(&mut self, n: impl std::fmt::Display) {
        self.sep();
        let _ = write!(self.out, "{n}");
    }

    /// The line of `span` (0 in the prelude).
    pub(super) fn line_val(&mut self, span: Span) {
        let n = match span.file {
            FileId::Prelude => 0,
            FileId::User(_) => self.sm.loc(span).line,
        };
        self.num(n);
    }

    /// `"k": n`, the line of `span`.
    pub(super) fn line(&mut self, k: &str, span: Span) {
        self.key(k);
        self.line_val(span);
    }

    /// `"k": "v"`.
    pub(super) fn field(&mut self, k: &str, v: &str) {
        self.key(k).str(v);
    }

    pub(super) fn bool(&mut self, b: bool) {
        self.sep();
        self.out.push_str(if b { "true" } else { "false" });
    }

    pub(super) fn null(&mut self) {
        self.sep();
        self.out.push_str("null");
    }

    pub(super) fn open(&mut self, c: char) {
        self.sep();
        self.out.push(c);
    }

    pub(super) fn close(&mut self, c: char) {
        self.out.push(c);
    }

    pub(super) fn list<I: IntoIterator>(
        &mut self,
        items: I,
        mut f: impl FnMut(&mut Self, I::Item) -> Res,
    ) -> Res {
        self.open('[');
        for it in items {
            f(self, it)?;
        }
        self.close(']');
        Ok(())
    }

    /// `{"name": {`, an object of one constructor; `end_ctor` closes it.
    pub(super) fn wrap(&mut self, name: &str) {
        self.open('{');
        self.key(name);
        self.open('{');
    }

    /// Opens constructor `name` with fields, the encoding of `| name (line : Nat) …`; the
    /// caller writes the other fields and `end_ctor`s.
    pub(super) fn ctor(&mut self, name: &str, span: Span) {
        self.wrap(name);
        self.line("line", span);
    }

    pub(super) fn end_ctor(&mut self) {
        self.close('}');
        self.close('}');
    }

    pub(super) fn kind(&mut self, k: Kind) {
        self.str(k.name());
    }
}
