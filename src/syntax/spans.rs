//! `SpansMut`, every span a node holds, visited mutably: elaboration moves a lowered item's
//! spans onto its anchor (`surface::elaborate`). Here are the trait and its impls for the
//! containers and leaves; each node's impl is beside the node (`ty.rs`, `expr.rs`, `decl.rs`),
//! and destructures it whole, so a field added to the AST does not compile until its spans are
//! visited.

use super::*;

pub trait SpansMut {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span));
}

impl SpansMut for Span {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        f(self)
    }
}

impl<T: SpansMut> SpansMut for Vec<T> {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        self.iter_mut().for_each(|x| x.spans_mut(f))
    }
}

impl<T: SpansMut> SpansMut for Option<T> {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        if let Some(x) = self {
            x.spans_mut(f)
        }
    }
}

impl<T: SpansMut + ?Sized> SpansMut for Box<T> {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        (**self).spans_mut(f)
    }
}

impl<A: SpansMut, B: SpansMut> SpansMut for (A, B) {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        self.0.spans_mut(f);
        self.1.spans_mut(f);
    }
}

/// Spanless leaves, so a `(String, Span)` pair visits through the pair impl.
impl SpansMut for String {
    fn spans_mut(&mut self, _: &mut dyn FnMut(&mut Span)) {}
}
