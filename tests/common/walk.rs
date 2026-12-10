//! Whole-tree walks over blocks and expressions on `syntax::Child`'s child walk: a pre-order
//! iterator over shared references and a pre-order visit over mutable ones, both children left
//! to right, plus the bodies of a program's user-file items.

use weir::syntax::{Block, Child, ChildMut, Program};

use super::user;

/// Pre-order iterator over the nodes under some roots (`nodes`).
pub struct Nodes<'a>(Vec<Child<'a>>);

impl<'a> Iterator for Nodes<'a> {
    type Item = Child<'a>;

    fn next(&mut self) -> Option<Child<'a>> {
        let n = self.0.pop()?;
        let at = self.0.len();
        n.children(|c| self.0.push(c));
        self.0[at..].reverse();
        Some(n)
    }
}

/// Every node under `roots`, roots included, parents first, children left to right.
pub fn nodes<'a>(roots: impl IntoIterator<Item = Child<'a>>) -> Nodes<'a> {
    let mut stack: Vec<Child<'a>> = roots.into_iter().collect();
    stack.reverse();
    Nodes(stack)
}

/// Visits `n` and every node under it, parents first (a visit sees the children it adds),
/// children left to right.
pub fn walk_mut(mut n: ChildMut<'_>, f: &mut impl FnMut(ChildMut<'_>)) {
    f(n.reborrow());
    n.children(|c| walk_mut(c, f));
}

/// The bodies of the user file's items: struct drop bodies, functions, consts, externs, then
/// handler clauses and finally blocks.
pub fn user_bodies(p: &Program) -> impl Iterator<Item = &Block> {
    let drops = (p.structs.iter().filter(|s| user(s.span))).filter_map(|s| s.drop.as_ref());
    let handlers = p.handlers.iter().filter(|h| user(h.span));
    (drops.map(|d| &d.body))
        .chain(p.fns.iter().filter(|x| user(x.span)).map(|x| &x.body))
        .chain(p.consts.iter().filter(|x| user(x.span)).map(|x| &x.body))
        .chain(
            p.externs
                .iter()
                .filter(|x| user(x.span))
                .filter_map(|x| x.body.as_ref()),
        )
        .chain(handlers.flat_map(|h| h.clauses.iter().map(|c| &c.body).chain(&h.finally)))
}

/// `user_bodies`, mutably.
pub fn user_bodies_mut(p: &mut Program) -> impl Iterator<Item = &mut Block> {
    let drops = (p.structs.iter_mut().filter(|s| user(s.span))).filter_map(|s| s.drop.as_mut());
    let handlers = p.handlers.iter_mut().filter(|h| user(h.span));
    (drops.map(|d| &mut d.body))
        .chain(
            p.fns
                .iter_mut()
                .filter(|x| user(x.span))
                .map(|x| &mut x.body),
        )
        .chain(
            p.consts
                .iter_mut()
                .filter(|x| user(x.span))
                .map(|x| &mut x.body),
        )
        .chain(
            p.externs
                .iter_mut()
                .filter(|x| user(x.span))
                .filter_map(|x| x.body.as_mut()),
        )
        .chain(
            handlers.flat_map(|h| {
                (h.clauses.iter_mut().map(|c| &mut c.body)).chain(h.finally.as_mut())
            }),
        )
}
