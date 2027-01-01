"""The adversarial routes past routes.py's matrix (x-*): each a hand-written program, surface `.weir` or
Core W `.w`. routes() yields (id, program, extension, note). An id ending `-h` uses the item after a
hazard (a write, a push, a destroy, a scope end); `-n` is its neighbour with no hazard.
"""

USES = 'use std::buf::{Buf};\nuse std::iter::{Iterator};\n'

CUR = '''struct Cur<T>: forget {
    b: &Buf<T>,
    i: usize,
}

impl<T> Iterator for Cur<T> {
    type Item = &T;

    fn next(&mut self) -> Option<&T> {
        let i = self.i;
        if i < self.b.len {
            self.i = i +% 1;
            Some(&self.b[i])
        } else {
            None
        }
    }
}
'''

SETUP = '''    let xs: Buf<Int> = Buf::new();
    xs.push(3);
    xs.push(4);
'''
SETUP2 = SETUP + '''    let ys: Buf<Int> = Buf::new();
    ys.push(5);
    ys.push(6);
'''
WRITE = '    if 0 < xs.len { xs[0] = 9 };\n'
PUSH = '''    let j = 0;
    while j < 40 {
        xs.push(5);
        j = j +% 1;
    };
'''
HAZ = {'w': WRITE, 'p': PUSH, 'd': '    destroy xs;\n', 'n': ''}
USE = 'match x { Some(r) => *r, None => 0 }'
# `Buf<&Int>`'s own `iter()` yields `& &Int`.
USE2 = 'match x { Some(r) => **r, None => 0 }'


def cursor_with(body, item='&T', name='Cur', field='b: &Buf<T>,', extra_fields='', bound='<T>', row=''):
    return f'''struct {name}<T>: forget {{
    {field}
    i: usize,{extra_fields}
}}

impl{bound} Iterator for {name}<T> {{
    type Item = {item};

    fn next(&mut self) -> Option<{item}>{row} {{
{body}
    }}
}}
'''


def idx(el, ln='self.b.len', pre=''):
    return f'''{pre}        let i = self.i;
        if i < {ln} {{
            self.i = i +% 1;
            Some({el})
        }} else {{
            None
        }}'''


PULL = '        let i = self.i;\n        self.i = i +% 1;\n'


def mainp(body, row=' with Alloc'):
    return f'fn main() -> Int{row} {{\n{body}}}\n'


def simple(items, mk, haz, use=USE, setup=SETUP, pull='    let x = it.next();\n'):
    """`main`: the setup, a cursor `it` made by `mk`, one pull, the hazard, the use."""
    return USES + '\n' + items + '\n' + mainp(setup + f'    let it = {mk};\n' + pull + HAZ[haz] + f'    {use}\n')


def routes():
    out = []

    def add(rid, prog, note='', ext='.weir'):
        out.append((rid, prog, ext, note))

    # ---- A. reborrow chains inside `next` -----------------------------------------------------------
    chains = {
        'deref': idx('&(*self).b[i]'),
        'let-shared': PULL + '        let s = &*self;\n        if i < s.b.len { Some(&s.b[i]) } else { None }',
        'let-mut-then-shared': PULL + '        let s = &mut *self;\n        let t = &*s;\n'
        '        if i < t.b.len { Some(&t.b[i]) } else { None }',
        'copy-field': idx('&bb[i]', 'bb.len', pre='        let bb = self.b;\n'),
        'reborrow-field': idx('&bb[i]', 'bb.len', pre='        let bb = &*self.b;\n'),
        'get-ref': idx('self.b.index_ref(i)'),
        'call-field': idx('at(self.b, i)'),
        'call-self': idx('at2(&*self, i)'),
        'match-call': PULL + '''        match at_opt(self.b, i) {
            Some(r) => Some(r),
            None => None,
        }''',
        'if-join-self': idx('if i == 0 { &self.b[i] } else { &self.b[0] }'),
        'nested-block': PULL + '        {\n            let c = &*self;\n            let d = c.b;\n'
        '            if i < d.len { Some(&d[i]) } else { None }\n        }',
    }
    helpers = '''fn at<T>(b: &Buf<T>, i: usize) -> &T requires i < b.len {
    &b[i]
}

fn at2<T>(c: &Cur<T>, i: usize) -> &T requires i < c.b.len {
    &c.b[i]
}

fn at_opt<T>(b: &Buf<T>, i: usize) -> Option<&T> {
    if i < b.len { Some(&b[i]) } else { None }
}
'''
    for name, body in chains.items():
        items = cursor_with(body) + ('\n' + helpers if 'at' in body else '')
        for haz in 'wpn':
            add(f'x-rb-{name}-{haz}-loc', simple(items, 'Cur { b: &xs, i: 0 }', haz))
        # returned from a fn whose cursor is a local, then the hazard in main
        for haz in 'wn':
            add(f'x-rb-{name}-{haz}-ret', USES + '\n' + items + '''
fn first(b: &Buf<Int>) -> Option<&Int> {
    let it = Cur { b, i: 0 };
    it.next()
}

''' + mainp(SETUP + '    let x = first(&xs);\n' + HAZ[haz] + f'    {USE}\n'))

    # ---- A2. the receiver itself, or a join with it ---------------------------------------------------
    selfish = {
        'field-i': (idx('&self.i'), '&usize'),
        'join-i': (idx('if i == 0 { &self.b[i] } else { &self.j }'), '&T'),
        'self-b': (idx('self.b'), '&Buf<T>'),
        'ref-self-b': (idx('&self.b'), '& &Buf<T>'),
    }
    for name, (body, item) in selfish.items():
        extra = '\n    j: T,' if name == 'join-i' else ''
        bound = '<T>'
        items = cursor_with(body, item=item.replace('T', 'T'), extra_fields=extra, bound=bound)
        ity = item.replace('T', 'Int')
        use = {'&usize': 'match x { Some(r) => r.wrap::<Int>(), None => 0 }'.replace('r.wrap', '(*r).wrap'),
               '&T': USE, '&Buf<T>': 'match x { Some(b) => b.len.wrap::<Int>(), None => 0 }',
               '& &Buf<T>': 'match x { Some(b) => b.len.wrap::<Int>(), None => 0 }'}[item]
        mk = 'Cur { b: &xs, i: 0, j: 7 }' if name == 'join-i' else 'Cur { b: &xs, i: 0 }'
        for haz in 'pn':
            add(f'x-self-{name}-{haz}-loc', simple(items, mk, haz, use=use))
        # the item outlives the cursor: returned from the fn the cursor is a local of
        mkp = mk.replace('&xs', 'b')
        add(f'x-self-{name}-n-ret', USES + '\n' + items + f'''
fn first(b: &Buf<Int>) -> Option<{ity}> {{
    let it = {mkp};
    let x = it.next();
    x
}}

''' + mainp(SETUP + '    let x = first(&xs);\n' + f'    {use}\n'))

    # the cursor handed out as an item: a copy of itself
    items = CUR + '\n' + cursor_with(idx('Cur { b: self.b, i: 0 }'), item='Cur<T>', name='Outer')
    for haz in 'wpn':
        add(f'x-self-copy-cursor-{haz}-loc', USES + '\n' + items + '\n' + mainp(
            SETUP + '    let it = Outer { b: &xs, i: 0 };\n    let c = it.next();\n'
            '    let x = match c { Some(d) => { let e = d; e.next() }, None => None };\n' + HAZ[haz]
            + f'    {USE}\n'))

    # ---- B. double reference: the cursor holds `&&Buf` ------------------------------------------------
    dbl = cursor_with(idx('&bb[i]', 'bb.len', pre='        let bb = *self.b;\n'), field='b: & &Buf<T>,')
    add('x-dbl-w-loc', USES + '\n' + dbl + '\n' + mainp(
        SETUP + '    let bref = &xs;\n    let it = Cur { b: &bref, i: 0 };\n    let x = it.next();\n' + WRITE
        + f'    {USE}\n'))
    add('x-dbl-reassign-w-loc', USES + '\n' + dbl + '\n' + mainp(
        SETUP2 + '    let bref = &xs;\n    let it = Cur { b: &bref, i: 0 };\n    let x = it.next();\n'
        '    bref = &ys;\n' + WRITE + f'    {USE}\n'))
    add('x-dbl-reassign-n-loc', USES + '\n' + dbl + '\n' + mainp(
        SETUP2 + '    let bref = &xs;\n    let it = Cur { b: &bref, i: 0 };\n    let x = it.next();\n'
        '    bref = &ys;\n' + f'    {USE}\n'))
    for haz in 'wpdn':
        add(f'x-dbl-local-{haz}-ret', USES + '\n' + dbl + '''
fn first(b: &Buf<Int>) -> Option<&Int> {
    let bref = b;
    let it = Cur { b: &bref, i: 0 };
    it.next()
}

''' + mainp(SETUP + '    let x = first(&xs);\n' + HAZ[haz] + f'    {USE}\n'))
    # through a struct the cursor borrows, holding the shared borrow
    wrap = '''struct W<T>: forget {
    b: &Buf<T>,
}

''' + cursor_with(idx('&bb[i]', 'bb.len', pre='        let w = self.w;\n        let bb = w.b;\n'),
                  field='w: &W<T>,')
    for haz in 'wpn':
        add(f'x-wrap-{haz}-loc', USES + '\n' + wrap + '\n' + mainp(
            SETUP + '    let w = W { b: &xs };\n    let it = Cur { w: &w, i: 0 };\n    let x = it.next();\n'
            + HAZ[haz] + f'    {USE}\n'))
    add('x-wrap-local-w-ret', USES + '\n' + wrap + '''
fn first(b: &Buf<Int>) -> Option<&Int> {
    let w = W { b };
    let it = Cur { w: &w, i: 0 };
    it.next()
}

''' + mainp(SETUP + '    let x = first(&xs);\n' + WRITE + f'    {USE}\n'))
    add('x-wrap-local-n-ret', USES + '\n' + wrap + '''
fn first(b: &Buf<Int>) -> Option<&Int> {
    let w = W { b };
    let it = Cur { w: &w, i: 0 };
    it.next()
}

''' + mainp(SETUP + '    let x = first(&xs);\n' + f'    {USE}\n'))
    # the cursor holds an `&mut` to a struct holding the shared borrow (an `&mut` past its borrow)
    mwrap = wrap.replace('w: &W<T>,', 'w: &mut W<T>,').replace('let w = self.w;', 'let w = &*self.w;')
    for haz in 'wn':
        add(f'x-mut-wrap-{haz}-loc', USES + '\n' + mwrap + '\n' + mainp(
            SETUP + '    let w = W { b: &xs };\n    let it = Cur { w: &mut w, i: 0 };\n    let x = it.next();\n'
            + HAZ[haz] + f'    {USE}\n'))
    add('x-mut-wrap-swap-h-loc', USES + '\n' + mwrap + '\n' + mainp(
        SETUP2 + '    let w = W { b: &xs };\n    let it = Cur { w: &mut w, i: 0 };\n    let x = it.next();\n'
        '    it.w.b = &ys;\n' + WRITE + f'    {USE}\n'),
        'the cursor re-points its `&mut W` at `ys`, then `xs` is written while the item lives')

    # ---- C. generic adapters ----------------------------------------------------------------------
    ads = {
        'filter': ('Cur { b: &xs, i: 0 }.filter(|r| **r > 0)', 'it.next()'),
        'map-id': ('Cur { b: &xs, i: 0 }.map(|r| r)', 'it.next()'),
        'take': ('Cur { b: &xs, i: 0 }.take(1)', 'it.next()'),
        'skip': ('Cur { b: &xs, i: 0 }.skip(1)', 'it.next()'),
        'step-by': ('Cur { b: &xs, i: 0 }.step_by(1)', 'it.next()'),
        'take-while': ('Cur { b: &xs, i: 0 }.take_while(|r| **r > 0)', 'it.next()'),
        'skip-while': ('Cur { b: &xs, i: 0 }.skip_while(|r| **r > 5)', 'it.next()'),
        'enumerate': ('Cur { b: &xs, i: 0 }.enumerate()', 'match it.next() { Some((_, r)) => Some(r), None => None }'),
        'chain': ('Cur { b: &xs, i: 0 }.chain(Cur { b: &xs, i: 1 })', 'it.next()'),
        'zip': ('Cur { b: &xs, i: 0 }.zip(Cur { b: &xs, i: 1 })', 'match it.next() { Some((r, _)) => Some(r), None => None }'),
        'find': (None, 'Cur { b: &xs, i: 0 }.find(|r| **r == 3)'),
        'last': (None, 'Cur { b: &xs, i: 0 }.last()'),
        'nth': (None, 'Cur { b: &xs, i: 0 }.nth(0)'),
        'map-filter': ('Cur { b: &xs, i: 0 }.map(|r| r).filter(|r| **r > 0).take(2)', 'it.next()'),
    }
    for name, (mk, pull) in ads.items():
        for haz in 'wpdn':
            if mk is None:
                body = SETUP + f'    let x = {pull};\n'
            else:
                body = SETUP + f'    let it = {mk};\n    let x = {pull};\n'
            add(f'x-ad-{name}-{haz}-loc', USES + '\n' + CUR + '\n' + mainp(body + HAZ[haz] + f'    {USE}\n'))
        # the adapter's item returned from a fn whose cursor is local
        if mk is None:
            fb = f'    {pull}\n'
        else:
            fb = f'    let it = {mk};\n    {pull}\n'
        add(f'x-ad-{name}-w-ret', USES + '\n' + CUR + '\nfn first(xs: &Buf<Int>) -> Option<&Int> {\n'
            + fb.replace('&xs', 'xs') + '}\n\n' + mainp(SETUP + '    let x = first(&xs);\n' + WRITE + f'    {USE}\n'))
    # zip of two sources: write the second
    add('x-ad-zip2-w-loc', USES + '\n' + CUR + '\n' + mainp(
        SETUP2 + '    let it = Cur { b: &xs, i: 0 }.zip(Cur { b: &ys, i: 0 });\n'
        '    let p = it.next();\n    if 0 < ys.len { ys[0] = 9 };\n'
        '    match p { Some((_, r)) => *r, None => 0 }\n'))
    add('x-ad-chain2-w-loc', USES + '\n' + CUR + '\n' + mainp(
        SETUP2 + '    let it = Cur { b: &xs, i: 2 }.chain(Cur { b: &ys, i: 0 });\n'
        '    let x = it.next();\n    if 0 < ys.len { ys[0] = 9 };\n' + f'    {USE}\n'))
    # collect into a Buf<&T>, a fold, a for loop keeping the last item
    for haz in 'wpdn':
        add(f'x-ad-collect-{haz}-loc', USES + '\n' + CUR + '\n' + mainp(
            SETUP + '    let v = Cur { b: &xs, i: 0 }.collect();\n' + HAZ[haz]
            + '    let x = v.pop();\n' + f'    {USE}\n'))
        add(f'x-ad-fold-{haz}-loc', USES + '\n' + CUR + '\n' + mainp(
            SETUP + '    let x = Cur { b: &xs, i: 0 }.fold(None, |acc, r| { *acc = Some(r) });\n' + HAZ[haz]
            + f'    {USE}\n'))
        add(f'x-ad-for-last-{haz}-loc', USES + '\n' + CUR + '\n' + mainp(
            SETUP + '    let x = None;\n    for r in (Cur { b: &xs, i: 0 }) {\n        x = Some(r);\n    };\n'
            + HAZ[haz] + f'    {USE}\n'))
        add(f'x-ad-whilelet-{haz}-loc', USES + '\n' + CUR + '\n' + mainp(
            SETUP + '    let x = None;\n    let it = Cur { b: &xs, i: 0 };\n'
            '    while let Some(r) = it.next() {\n        x = Some(r);\n    };\n' + HAZ[haz] + f'    {USE}\n'))
        add(f'x-ad-push-into-buf-{haz}-loc', USES + '\n' + CUR + '\n' + mainp(
            SETUP + '    let v: Buf<&Int> = Buf::new();\n    let it = Cur { b: &xs, i: 0 };\n'
            '    if let Some(r) = it.next() { v.push(r) };\n' + HAZ[haz]
            + '    let x = v.pop();\n' + f'    {USE}\n'))
        add(f'x-ad-option-map-{haz}-loc', USES + '\n' + CUR + '\n' + mainp(
            SETUP + '    let it = Cur { b: &xs, i: 0 };\n    let x = it.next().map(|r| r);\n' + HAZ[haz]
            + f'    {USE}\n'))
    # the loop body writes the source while the cursor runs
    add('x-ad-for-push-h-loc', USES + '\n' + CUR + '\n' + mainp(
        SETUP + '    let s = 0;\n    for r in (Cur { b: &xs, i: 0 }) {\n        s = s +% *r;\n        xs.push(5);\n    };\n'
        '    s\n'))
    # a user peekable: the peeked item stored in the adapter. `A: forget` and the `replace`: a
    # `forget` struct holds no `destruct` `Option<A>` (R-Kinds) and assigning over one drops it
    # implicitly (W-ExplicitDrop); both refused every `x-ad-peek-*` row (`x-ad-peek-next-n-loc`).
    peek = '''struct Peek<I, A: forget>: forget {
    inner: I,
    top: Option<A>,
}

impl<I: Iterator<Item = A>, A: forget> Iterator for Peek<I, A> {
    type Item = A;

    fn next(&mut self) -> Option<A> with I::E {
        match self.top.take() {
            Some(a) => Some(a),
            None => self.inner.next(),
        }
    }
}

impl<I: Iterator<Item = A>, A: forget> Peek<I, A> {
    fn peek(&mut self) -> Option<&A> with I::E {
        if self.top.is_none() {
            let old = replace(&mut self.top, self.inner.next());
            forget old;
        };
        self.top.as_ref()
    }
}
'''
    for haz in 'wpdn':
        add(f'x-ad-peek-next-{haz}-loc', USES + '\n' + CUR + '\n' + peek + '\n' + mainp(
            SETUP + '    let it = Peek { inner: Cur { b: &xs, i: 0 }, top: None };\n    let x = it.next();\n'
            + HAZ[haz] + f'    {USE}\n'))
        add(f'x-ad-peek-peek-{haz}-loc', USES + '\n' + CUR + '\n' + peek + '\n' + mainp(
            SETUP + '    let it = Peek { inner: Cur { b: &xs, i: 0 }, top: None };\n'
            '    let p = it.peek();\n    let x = match p { Some(r) => Some(*r), None => None };\n'
            + HAZ[haz] + f'    {USE}\n'))
    # by-reference adapter: the outer cursor holds `&mut I`
    byref = '''struct ByRef<I> {
    c: &mut I,
}

impl<I: Iterator> Iterator for ByRef<I> {
    type Item = I::Item;

    fn next(&mut self) -> Option<I::Item> with I::E {
        self.c.next()
    }
}
'''
    for haz in 'wpn':
        add(f'x-ad-byref-{haz}-loc', USES + '\n' + CUR + '\n' + byref + '\n' + mainp(
            SETUP + '    let inner = Cur { b: &xs, i: 0 };\n    let it = ByRef { c: &mut inner };\n'
            '    let x = it.next();\n' + HAZ[haz] + f'    {USE}\n'))
        add(f'x-ad-for-mut-{haz}-loc', USES + '\n' + CUR + '\n' + mainp(
            SETUP + '    let it = Cur { b: &xs, i: 0 };\n    let x = None;\n    for r in &mut it {\n'
            '        x = Some(r);\n    };\n' + HAZ[haz] + f'    {USE}\n'))
    # generic consumers: the item comes back through a generic fn
    gfirst = '''fn first<I: Iterator>(it: I) -> Option<I::Item> with I::E {
    let j = it;
    j.next()
}

fn first_ref<I: Iterator>(it: &mut I) -> Option<I::Item> with I::E {
    it.next()
}
'''
    for haz in 'wpdn':
        add(f'x-gen-first-{haz}-loc', USES + '\n' + CUR + '\n' + gfirst + '\n' + mainp(
            SETUP + '    let x = first(Cur { b: &xs, i: 0 });\n' + HAZ[haz] + f'    {USE}\n'))
        add(f'x-gen-first-ref-{haz}-loc', USES + '\n' + CUR + '\n' + gfirst + '\n' + mainp(
            SETUP + '    let it = Cur { b: &xs, i: 0 };\n    let x = first_ref(&mut it);\n' + HAZ[haz]
            + f'    {USE}\n'))
    add('x-gen-first-ref-local-w-ret', USES + '\n' + CUR + '\n' + gfirst + '''
fn pull(b: &Buf<Int>) -> Option<&Int> {
    let it = Cur { b, i: 0 };
    first_ref(&mut it)
}

''' + mainp(SETUP + '    let x = pull(&xs);\n' + WRITE + f'    {USE}\n'))

    # ---- D. a cursor holding an owner, a handle or interior mutability --------------------------------
    owned = {
        'rc': ('r: Rc<Buf<Int>>,', 'self.r.len', '&(*self.r)[i]', 'OC { r: rc(xs), i: 0 }'),
        'box-arr': ('b: Box<[Int; 4]>,', '4', '&(*self.b)[i]', 'OC { b: Box::new([3, 4, 5, 6]), i: 0 }'),
        'buf': ('b: Buf<Int>,', 'self.b.len', '&self.b[i]', 'OC { b: xs, i: 0 }'),
        'arr': ('a: [Int; 4],', '4', '&self.a[i]', 'OC { a: [3, 4, 5, 6], i: 0 }'),
        'rc-read': ('r: Rc<Buf<Int>>,', 'bb.len', '&bb[i]', 'OC { r: rc(xs), i: 0 }'),
    }
    for name, (field, ln, el, mk) in owned.items():
        pre = '        let bb = &*self.r;\n' if name == 'rc-read' else ''
        items = f'''struct OC {{
    {field}
    i: usize,
}}

impl Iterator for OC {{
    type Item = &Int;

    fn next(&mut self) -> Option<&Int> {{
{idx(el, ln, pre=pre)}
    }}
}}
'''
        add(f'x-own-{name}-d-loc', USES + '\n' + items + '\n' + mainp(
            SETUP + f'    let it = {mk};\n    let x = it.next();\n    destroy it;\n    {USE}\n'))
        add(f'x-own-{name}-n-ret', USES + '\n' + items + f'''
fn first(xs: Buf<Int>) -> Option<&Int> with Alloc {{
    let it = {mk};
    it.next()
}}

''' + mainp(SETUP + f'    let x = first(xs);\n    {USE}\n'))
    # a cursor over an arena `Ref` it holds by value, copied out
    for haz, h in (('wh', '    (*r)[0] = 9;\n'), ('n', '')):
        add(f'x-own-ref-copy-{haz}-loc', '''use std::iter::{Iterator};

struct RC<P>: forget {
    r: P,
    i: usize,
}

impl Iterator for RC<Ref<[Int; 4]>> {
    type Item = &Int;

    fn next(&mut self) -> Option<&Int> {
        let r = self.r;
        let i = self.i;
        if i < 4 {
            self.i = i +% 1;
            Some(&(*r)[i])
        } else {
            None
        }
    }
}

''' + mainp('    let a = arena();\n    let r = alloc_ref(a, [3, 4, 5, 6]);\n    let it = RC { r, i: 0 };\n'
            '    let x = it.next();\n' + h + f'    {USE}\n'))
    # a cursor over `&Mutex`, `&Atomic`, `&OnceCell`
    add('x-int-mutex-h-loc', '''use std::iter::{Iterator};

struct MC: forget {
    m: &Mutex<[Int; 4]>,
    i: usize,
}

impl Iterator for MC {
    type Item = &Int;

    fn next(&mut self) -> Option<&Int> with Lock {
        let i = self.i;
        self.i = i +% 1;
        Some(self.m.with_lock(|a| &a[0]))
    }
}

''' + mainp('    let m = mutex([3, 4, 5, 6]);\n    let it = MC { m: &m, i: 0 };\n    let x = it.next();\n'
            '    m.with_lock(|a| { a[0] = 9 });\n' + f'    {USE}\n', ' with Lock'))
    for haz, h in (('w', '    a.store(9, SeqCst);\n'), ('n', '')):
        add(f'x-int-atomic-{haz}-loc', '''use std::iter::{Iterator};

struct AC: forget {
    a: &Atomic<Int>,
    i: usize,
}

impl Iterator for AC {
    type Item = &Atomic<Int>;

    fn next(&mut self) -> Option<&Atomic<Int>> {
        let i = self.i;
        self.i = i +% 1;
        if i < 1 { Some(self.a) } else { None }
    }
}

''' + mainp('    let a = atomic(3);\n    let it = AC { a: &a, i: 0 };\n    let x = it.next();\n' + h
            + '    match x { Some(r) => r.load(SeqCst), None => 0 }\n', ''))
    for haz, h in (('d', '    destroy c;\n'), ('n', '')):
        add(f'x-int-oncecell-{haz}-loc', '''use std::cell::{OnceCell};
use std::iter::{Iterator};

struct CC: forget {
    c: &OnceCell<Int>,
    i: usize,
}

impl Iterator for CC {
    type Item = &Int;

    fn next(&mut self) -> Option<&Int> {
        let i = self.i;
        self.i = i +% 1;
        if i < 1 { self.c.get() } else { None }
    }
}

''' + mainp('    let c: OnceCell<Int> = OnceCell::new();\n    let _ = c.try_set(3);\n'
            '    let it = CC { c: &c, i: 0 };\n    let x = it.next();\n' + h + f'    {USE}\n'))

    # ---- E. `next` stores into `self` a borrow of `self`; a self-referential cursor ------------------
    sref = '''struct SC<T>: forget {
    b: &Buf<T>,
    i: usize,
    p: &usize,
}

impl<T> Iterator for SC<T> {
    type Item = &usize;

    fn next(&mut self) -> Option<&usize> {
%s
    }
}
'''
    add('x-selfref-store-in-next-n-ret', USES + '\n' + sref.replace('%s', '        self.p = &self.i;\n        Some(self.p)') + '''
fn first(b: &Buf<Int>) -> Option<&usize> {
    let z: usize = 0;
    let it = SC { b, i: 0, p: &z };
    it.next()
}

''' + mainp(SETUP + '    let x = first(&xs);\n    match x { Some(r) => (*r).wrap::<Int>(), None => 0 }\n'))
    for site in ('loc', 'ret'):
        if site == 'loc':
            body = (SETUP + '    let z: usize = 0;\n    let it = SC { b: &xs, i: 0, p: &z };\n    it.p = &it.i;\n'
                    '    let x = it.next();\n    destroy it;\n    match x { Some(r) => (*r).wrap::<Int>(), None => 0 }\n')
            add(f'x-selfref-main-d-{site}', USES + '\n' + sref.replace('%s', '        Some(self.p)') + '\n' + mainp(body))
        else:
            add(f'x-selfref-main-n-{site}', USES + '\n' + sref.replace('%s', '        Some(self.p)') + '''
fn first(b: &Buf<Int>) -> Option<&usize> {
    let z: usize = 0;
    let it = SC { b, i: 0, p: &z };
    it.p = &it.i;
    it.next()
}

''' + mainp(SETUP + '    let x = first(&xs);\n    match x { Some(r) => (*r).wrap::<Int>(), None => 0 }\n'))
    add('x-selfref-local-z-n-ret', USES + '\n' + sref.replace('%s', '        Some(self.p)') + '''
fn first(b: &Buf<Int>) -> Option<&usize> {
    let z: usize = 0;
    let it = SC { b, i: 0, p: &z };
    it.next()
}

''' + mainp(SETUP + '    let x = first(&xs);\n    match x { Some(r) => (*r).wrap::<Int>(), None => 0 }\n'))

    # ---- F. closure-typed fields and `dyn` ------------------------------------------------------------
    cf = '''use std::iter::{Iterator};

struct CF<F: Fn(usize) -> &Int>: forget {
    f: F,
    i: usize,
}

fn cf<F: Fn(usize) -> &Int>(f: F) -> CF<F> {
    CF { f, i: 0 }
}

impl<F: Fn(usize) -> &Int> Iterator for CF<F> {
    type Item = &Int;

    fn next(&mut self) -> Option<&Int> with F::E {
        let i = self.i;
        self.i = i +% 1;
        if i < 1 { Some(%s) } else { None }
    }
}

'''
    for call in ('self.f.call(i)',):
        add('x-clo-field-arr-w-loc', cf.replace('%s', call) + mainp(
            '    let a: [Int; 4] = [3, 4, 5, 6];\n    let it = cf(|i: usize| &a[0]);\n    let x = it.next();\n'
            '    a[0] = 9;\n' + f'    {USE}\n', ''))
        add('x-clo-field-ref-w-loc', 'use std::buf::{Buf};\n' + cf.replace('%s', call) + mainp(
            SETUP + '    let r = &xs;\n    let it = cf(|i: usize| &r[0]);\n    let x = it.next();\n' + WRITE
            + f'    {USE}\n'))
        add('x-clo-field-ref-n-loc', 'use std::buf::{Buf};\n' + cf.replace('%s', call) + mainp(
            SETUP + '    let r = &xs;\n    let it = cf(|i: usize| &r[0]);\n    let x = it.next();\n' + f'    {USE}\n'))
    # a closure field returning a copy, the item a borrow of the source the cursor holds
    add('x-clo-field-copy-w-loc', USES + '''
struct CG<F: Fn(usize) -> usize>: forget {
    b: &Buf<Int>,
    f: F,
    i: usize,
}

fn cg<F: Fn(usize) -> usize>(b: &Buf<Int>, f: F) -> CG<F> {
    CG { b, f, i: 0 }
}

impl<F: Fn(usize) -> usize> Iterator for CG<F> {
    type Item = &Int;

    fn next(&mut self) -> Option<&Int> with F::E {
        let i = self.f.call(self.i);
        self.i = self.i +% 1;
        if i < self.b.len { Some(&self.b[i]) } else { None }
    }
}

''' + mainp(SETUP + '    let it = cg(&xs, |i: usize| i);\n    let x = it.next();\n' + WRITE + f'    {USE}\n'))
    add('x-dyn-field-n-loc', '''use std::iter::{Iterator};

struct DF: forget {
    f: Box<dyn Fn(usize) -> &Int>,
    i: usize,
}

impl Iterator for DF {
    type Item = &Int;

    fn next(&mut self) -> Option<&Int> {
        let i = self.i;
        self.i = i +% 1;
        if i < 1 { Some((self.f)(i)) } else { None }
    }
}

''' + mainp('    let a: [Int; 4] = [3, 4, 5, 6];\n    let it = DF { f: |i: usize| &a[0], i: 0 };\n'
            '    let x = it.next();\n' + f'    {USE}\n'))
    for haz in 'wn':
        add(f'x-dyn-capture-{haz}-loc', USES + '\n' + CUR + '\n' + mainp(
            SETUP + '    let it = Cur { b: &xs, i: 0 };\n    let x = it.next();\n'
            f'    let k: Box<dyn Fn() -> Int> = || {USE};\n' + HAZ[haz] + '    k()\n'))
    # an item captured by a closure value of a type parameter, returned from a fn
    add('x-clo-return-w-ret', USES + '\n' + CUR + '''
fn reader<F: Fn() -> Int>(f: F) -> F {
    f
}

''' + mainp(SETUP + '    let it = Cur { b: &xs, i: 0 };\n    let x = it.next();\n'
            f'    let k = reader(|| {USE});\n' + WRITE + '    k.call()\n'))

    # ---- G. generic `T = &mut X` --------------------------------------------------------------------
    once = '''use std::iter::{Iterator};

struct Once<T> {
    v: Option<T>,
}

impl<T> Iterator for Once<T> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        %s
    }
}

'''
    for name, body in (('take', 'self.v.take()'),
                       ('match', 'let v = self.v.take();\n        match v { Some(a) => Some(a), None => None }')):
        for haz, h in (('w', '    n = 9;\n'), ('n', '')):
            add(f'x-gen-mut-once-{name}-{haz}-loc', once.replace('%s', body) + mainp(
                '    let n = 3;\n    let o = Once { v: Some(&mut n) };\n    let x = o.next();\n' + h
                + f'    {USE}\n', ''))
        add(f'x-gen-mut-once-{name}-twice-loc', once.replace('%s', body) + mainp(
            '    let n = 3;\n    let o = Once { v: Some(&mut n) };\n    let x = o.next();\n    let y = o.next();\n'
            '    match y { Some(q) => { *q = 9 }, None => () };\n' + f'    {USE}\n', ''))
    add('x-gen-mut-buf-w-loc', USES + '\n' + CUR + '\n' + mainp(
        '    let n = 3;\n    let xs: Buf<&mut Int> = Buf::new();\n    xs.push(&mut n);\n'
        '    let it = Cur { b: &xs, i: 0 };\n    let x = it.next();\n    n = 9;\n'
        '    match x { Some(r) => **r, None => 0 }\n'))
    add('x-gen-mut-buf-n-loc', USES + '\n' + CUR + '\n' + mainp(
        '    let n = 3;\n    let xs: Buf<&mut Int> = Buf::new();\n    xs.push(&mut n);\n'
        '    let it = Cur { b: &xs, i: 0 };\n    let x = it.next();\n'
        '    match x { Some(r) => **r, None => 0 }\n'))

    # ---- H. two cursors over one source ---------------------------------------------------------------
    for haz in 'wpn':
        add(f'x-two-cursors-{haz}-loc', USES + '\n' + CUR + '\n' + mainp(
            SETUP + '    let a = Cur { b: &xs, i: 0 };\n    let c = Cur { b: &xs, i: 1 };\n'
            '    let x = a.next();\n    let y = c.next();\n' + HAZ[haz]
            + '    (match x { Some(r) => *r, None => 0 }) +% (match y { Some(r) => *r, None => 0 })\n'))
    mcur = CUR.replace('&Buf<T>', '&mut Buf<T>').replace('&T', '&mut T').replace('Some(&self.b[i])', 'Some(&mut self.b[i])').replace('struct Cur', 'struct MCur').replace('for Cur', 'for MCur')
    add('x-two-cursors-mut-shared-loc', USES + '\n' + CUR + '\n' + mcur + '\n' + mainp(
        SETUP + '    let a = Cur { b: &xs, i: 0 };\n    let x = a.next();\n    let c = MCur { b: &mut xs, i: 0 };\n'
        '    let y = c.next();\n    match y { Some(q) => { *q = 9 }, None => () };\n' + f'    {USE}\n'))

    # ---- I. an item handed to a handler and read back ------------------------------------------------
    for haz in 'wn':
        add(f'x-keep-handler-{haz}-loc', USES + '''
effect Slot {
    fn put(r: keep &Int);
    fn get() -> Option<&Int>;
}

handler S(mut s: Option<&Int>) for Slot {
    fn put(r) {
        self.s = Some(r)
    }

    fn get() {
        self.s
    }
}

''' + CUR + '\n' + mainp(SETUP + '    let it = Cur { b: &xs, i: 0 };\n    let x0 = it.next();\n'
                         '    with S(None) {\n        if let Some(r) = x0 { put(r) };\n'
                         + HAZ[haz].replace('    ', '        ', 1) + '        let x = get();\n'
                         f'        {USE}\n    }}\n'))
    # a handler whose state holds the cursor, its op lending the item
    for haz in 'wn':
        add(f'x-state-cursor-{haz}-loc', USES + '''
effect Pull {
    fn pull() -> Option<&Int>;
}

handler P(mut c: Cur<Int>) for Pull {
    fn pull() {
        self.c.next()
    }
}

''' + CUR + '\n' + mainp(SETUP + '    let x = with P(Cur { b: &xs, i: 0 }) {\n        pull()\n    };\n'
                         + HAZ[haz] + f'    {USE}\n'))

    # ---- J. a cross-thread reader under an executor (routes.py's `task_port` emits it as a task
    # of a surface-local `TExec`, decision 13274); the `spawn_local` rows (`x-spawn-move-item`,
    # `x-spawn-cursor-in-child`) are retired with same-thread children (decision 13272) ----------
    for haz in 'wn':
        add(f'x-spawn-ws-{haz}-loc', USES + '\n' + CUR + '\n' + mainp(
            SETUP + '    let it = Cur { b: &xs, i: 0 };\n    let x = it.next();\n    let out = atomic(0);\n'
            '    with WorkStealing {\n        with n = NurseryOn {\n'
            f'            n.spawn(|| {{ out.store({USE}, SeqCst) }});\n'
            + HAZ[haz].replace('    ', '            ', 1) + '        }\n    };\n    out.load(SeqCst)\n'))

    # ---- K. copies whose type is a borrow: `T = &Int` elements, a parametric cursor --------------------
    ccur = '''struct CC<T>: forget {
    b: &Buf<T>,
    i: usize,
}

impl<T: copy> Iterator for CC<T> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        let i = self.i;
        if i < self.b.len {
            self.i = i +% 1;
            Some(self.b[i])
        } else {
            None
        }
    }
}
'''
    refs = '    let n = 3;\n    let m = 4;\n    let v: Buf<&Int> = Buf::new();\n    v.push(&n);\n    v.push(&m);\n'
    for haz, h in (('w', '    n = 9;\n'), ('n', '')):
        add(f'x-copy-ref-elems-{haz}-loc', USES + '\n' + ccur + '\n' + mainp(
            refs + '    let it = CC { b: &v, i: 0 };\n    let x = it.next();\n' + h + f'    {USE}\n'))
        add(f'x-copy-ref-elems-{haz}-ret', USES + '\n' + ccur + '''
fn first(v: &Buf<&Int>) -> Option<&Int> {
    let it = CC { b: v, i: 0 };
    it.next()
}

''' + mainp(refs + '    let x = first(&v);\n' + h + f'    {USE}\n'))
        add(f'x-copy-ref-elems-std-{haz}-loc', USES + '\n' + mainp(
            refs + '    let it = v.iter();\n    let x = it.next();\n' + h + f'    {USE2}\n'))
        add(f'x-copy-ref-elems-std-{haz}-ret', USES + '''
fn first(v: &Buf<&Int>) -> Option<& &Int> {
    let it = v.iter();
    it.next()
}

''' + mainp(refs + '    let x = first(&v);\n' + h + f'    {USE2}\n'))
    # the elements' referents destroyed (a Buf<&Buf<Int>>, the inner buffer destroyed)
    add('x-copy-ref-elems-d-loc', USES + '\n' + ccur + '\n' + mainp(
        SETUP + '    let v: Buf<&Buf<Int>> = Buf::new();\n    v.push(&xs);\n    let it = CC { b: &v, i: 0 };\n'
        '    let x = it.next();\n    destroy xs;\n    match x { Some(b) => b.len.wrap::<Int>(), None => 0 }\n'))

    # ---- L. into an enum payload the referent holds through a shared borrow ----------------------------
    var = '''struct VC: forget {
    o: &Option<Int>,
    i: usize,
}

impl Iterator for VC {
    type Item = &Int;

    fn next(&mut self) -> Option<&Int> {
        let i = self.i;
        self.i = i +% 1;
        if i < 1 {
            match self.o {
                Some(v) => Some(v),
                None => None,
            }
        } else {
            None
        }
    }
}
'''
    var2 = var.replace('struct VC', 'struct VD').replace('for VC', 'for VD').replace(
        '            match self.o {', '            let oo = self.o;\n            match oo {')
    for haz, h in (('w', '    o = None;\n'), ('s', '    o = Some(9);\n'), ('n', '')):
        add(f'x-variant-copied-{haz}-loc', 'use std::iter::{Iterator};\n\n' + var2 + '\n' + mainp(
            '    let o: Option<Int> = Some(3);\n    let it = VD { o: &o, i: 0 };\n    let x = it.next();\n' + h
            + f'    {USE}\n', ''))
        add(f'x-variant-copied-{haz}-ret', 'use std::iter::{Iterator};\n\n' + var2 + '''
fn first(o: &Option<Int>) -> Option<&Int> {
    let it = VD { o, i: 0 };
    it.next()
}

''' + mainp('    let o: Option<Int> = Some(3);\n    let x = first(&o);\n' + h + f'    {USE}\n', ''))
    for haz, h in (('w', '    o = None;\n'), ('s', '    o = Some(9);\n'), ('n', '')):
        add(f'x-variant-{haz}-loc', 'use std::iter::{Iterator};\n\n' + var + '\n' + mainp(
            '    let o: Option<Int> = Some(3);\n    let it = VC { o: &o, i: 0 };\n    let x = it.next();\n' + h
            + f'    {USE}\n', ''))
        add(f'x-variant-{haz}-ret', 'use std::iter::{Iterator};\n\n' + var + '''
fn first(o: &Option<Int>) -> Option<&Int> {
    let it = VC { o, i: 0 };
    it.next()
}

''' + mainp('    let o: Option<Int> = Some(3);\n    let x = first(&o);\n' + h + f'    {USE}\n', ''))
    # into an element's payload: a Buf<Option<Int>>
    bvar = cursor_with(PULL + '''        if i < self.b.len {
            match &self.b[i] {
                Some(v) => Some(v),
                None => None,
            }
        } else {
            None
        }''', item='&Int', field='b: &Buf<Option<Int>>,', name='BV', bound='')
    bvar = bvar.replace('struct BV<T>', 'struct BV').replace('for BV<T>', 'for BV')
    for haz, h in (('w', '    if 0 < xs.len { xs[0] = None };\n'), ('p', PUSH.replace('xs.push(5)', 'xs.push(Some(5))')),
                   ('n', '')):
        add(f'x-variant-elem-{haz}-loc', USES + '\n' + bvar + '\n' + mainp(
            '    let xs: Buf<Option<Int>> = Buf::new();\n    xs.push(Some(3));\n    let it = BV { b: &xs, i: 0 };\n'
            '    let x = it.next();\n' + h + f'    {USE}\n'))

    # ---- M. the cursor re-pointed after the pull; the cursor boxed inside the receiver ----------------
    for haz in 'wpn':
        add(f'x-repoint-{haz}-loc', USES + '\n' + CUR + '\n' + mainp(
            SETUP2 + '    let it = Cur { b: &xs, i: 0 };\n    let x = it.next();\n    it.b = &ys;\n' + HAZ[haz]
            + f'    {USE}\n'))
    boxed = CUR + '''
struct BC: forget {
    inner: Box<Cur<Int>>,
}

impl Iterator for BC {
    type Item = &Int;

    fn next(&mut self) -> Option<&Int> {
        let b = self.inner.b;
        let i = self.inner.i;
        if i < b.len {
            self.inner.i = i +% 1;
            Some(&b[i])
        } else {
            None
        }
    }
}
'''
    for haz in 'wdn':
        add(f'x-boxed-inner-{haz}-loc', USES + '\n' + boxed + '\n' + mainp(
            SETUP + '    let it = BC { inner: Box::new(Cur { b: &xs, i: 0 }) };\n    let x = it.next();\n'
            '    destroy it;\n' + HAZ[haz] + f'    {USE}\n'))
    # a field of the receiver holding an item main stored there
    last = '''struct LC<T>: forget {
    b: &Buf<T>,
    last: Option<&T>,
}

impl<T> Iterator for LC<T> {
    type Item = &T;

    fn next(&mut self) -> Option<&T> {
        self.last
    }
}
'''
    for haz, h in (('w', '    z = 9;\n'), ('n', '')):
        add(f'x-last-field-{haz}-loc', USES + '\n' + last + '\n' + mainp(
            SETUP + '    let z = 3;\n    let it = LC { b: &xs, last: Some(&z) };\n    let x = it.next();\n'
            + h + f'    {USE}\n'))
        add(f'x-last-field-{haz}-ret', USES + '\n' + last + '''
fn first(b: &Buf<Int>, z: &Int) -> Option<&Int> {
    let it = LC { b, last: Some(z) };
    it.next()
}

''' + mainp(SETUP + '    let z = 3;\n    let x = first(&xs, &z);\n' + h + f'    {USE}\n'))
    add('x-last-field-local-ret', USES + '\n' + last + '''
fn first(b: &Buf<Int>) -> Option<&Int> {
    let z = 3;
    let it = LC { b, last: Some(&z) };
    it.next()
}

''' + mainp(SETUP + '    let x = first(&xs);\n' + f'    {USE}\n'))

    # ---- N. the cursor made from a reborrow of an `&mut`; an enum cursor -------------------------------
    for haz, h in (('wm', '    if 0 < m.len { m[0] = 9 };\n'), ('w', WRITE), ('p', PUSH), ('n', '')):
        add(f'x-reborrow-src-{haz}-loc', USES + '\n' + CUR + '\n' + mainp(
            SETUP + '    let m = &mut xs;\n    let it = Cur { b: &*m, i: 0 };\n    let x = it.next();\n' + h
            + f'    {USE}\n'))
    add('x-reborrow-src-w-ret', USES + '\n' + CUR + '''
fn first(m: &mut Buf<Int>) -> Option<&Int> {
    let it = Cur { b: &*m, i: 0 };
    it.next()
}

''' + mainp(SETUP + '    let x = first(&mut xs);\n' + WRITE + f'    {USE}\n'))
    enum = '''enum EC<'a> {
    On(&Buf<Int>),
    Off,
}
'''
    ecur = '''enum EC {
    On(&Buf<Int>, usize),
    Off,
}

impl Iterator for EC {
    type Item = &Int;

    fn next(&mut self) -> Option<&Int> {
        match self {
            EC::On(b, i) => {
                let k = *i;
                let bb = *b;
                *i = k +% 1;
                if k < bb.len { Some(&bb[k]) } else { None }
            },
            EC::Off => None,
        }
    }
}
'''
    for haz in 'wpn':
        add(f'x-enum-cursor-{haz}-loc', USES + '\n' + ecur + '\n' + mainp(
            SETUP + '    let it = EC::On(&xs, 0);\n    let x = it.next();\n' + HAZ[haz] + f'    {USE}\n'))
    add('x-enum-cursor-off-h-loc', USES + '\n' + ecur + '\n' + mainp(
        SETUP + '    let it = EC::On(&xs, 0);\n    let x = it.next();\n    it = EC::Off;\n' + PUSH + f'    {USE}\n'))

    # ---- O. what the referent holds reached through a non-unique path (a `Ref` cell) -------------------
    vref = var2.replace('struct VD', 'struct VR').replace('for VD', 'for VR')
    for haz, h in (('w', '    let r2 = r;\n    (*r2) = None;\n'), ('n', '')):
        add(f'x-ref-enum-{haz}-loc', 'use std::iter::{Iterator};\n\n' + vref + '\n' + mainp(
            '    let a = arena();\n    let r = alloc_ref(a, Some(3));\n    let it = VR { o: &*r, i: 0 };\n'
            '    let x = it.next();\n' + h + f'    {USE}\n'))
    # control, no iterator: a write through a `Ref` copy under a shared borrow taken through another
    # (region cells are not frozen, core.md section 8 frozen-referent)
    add('x-ref-plain-write-control', mainp(
        '    let a = arena();\n    let r = alloc_ref(a, [3, 4, 5, 6]);\n    let p: &Int = &(*r)[0];\n'
        '    let r2 = r;\n    (*r2)[0] = 9;\n    *p\n'),
        'control: a region cell is not frozen by a shared borrow (core.md section 8, frozen-referent)')

    out.extend(core_routes())
    out.extend(clause_routes())
    return out


# ---------------------------------------------------------------------------------------------------
# Core W routes: what surface cannot say (a non-canonical handler of the trait effect, a stateful one,
# a non-tail op, extra parameters)
# ---------------------------------------------------------------------------------------------------

W_HEAD = '''effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
struct Two: forget { a: Int, b: Int }
struct Refs: forget { t: &Two, i: Int }
'''
W_CANON = '''handler Iter__Refs for Iter<Refs, &Int> {
    tail next(__self: &mut Refs) { let t = __self.t; Some<&Int>(&(*t).a) }
}
canon Iter<Refs, &Int> = Iter__Refs;
'''
W_USE = 'match x { Some(r) => *r, None => 0 }'


def core_routes():
    out = []

    def add(rid, prog, note=''):
        out.append((rid, prog, '.w', note))

    # a handler whose state borrows a pair it hands out of
    hs = W_HEAD + '''handler HS(q: &Two) for Iter<Refs, &Int> {
    tail next(__self: &mut Refs) { let t = self.q; Some<&Int>(&(*t).a) }
}
'''
    for haz, h in (('w', '    q.a = 9;\n'), ('n', '')):
        add(f'x-w-state-shared-{haz}-loc', hs + f'''fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    let q = Two {{ a: 5, b: 6 }};
    let it = Refs {{ t: &p, i: 0 }};
    let x = with h = HS(&q) {{ h.next(&mut it) }};
{h}    {W_USE}
}}
''')
    # a handler whose state holds an `&mut` and writes it on the next pull
    hm = W_HEAD + '''handler HM(mut q: &mut Two) for Iter<Refs, &Int> {
    tail next(__self: &mut Refs) { (*self.q).a = (*self.q).a +% 1; Some<&Int>(&(*self.q).a) }
}
'''
    add('x-w-state-mut-twice-loc', hm + f'''fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    let q = Two {{ a: 5, b: 6 }};
    let it = Refs {{ t: &p, i: 0 }};
    with h = HM(&mut q) {{
        let x = h.next(&mut it);
        let y = h.next(&mut it);
        {W_USE}
    }}
}}
''')
    # a handler state owning the pair, handed out (the state; 6930's R-iter-unlent-state-item, here by `let`)
    ho = W_HEAD + '''handler HO(n: Two) for Iter<Refs, &Int> {
    tail next(__self: &mut Refs) { let s = &self.n; Some<&Int>(&(*s).a) }
}
'''
    add('x-w-state-owned-escape-loc', ho + f'''fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    let it = Refs {{ t: &p, i: 0 }};
    let x = with h = HO(Two {{ a: 5, b: 6 }}) {{ h.next(&mut it) }};
    {W_USE}
}}
''')
    # a non-tail trait op: the item as a `resume` value
    rs = '''effect It<Self_, T> { once op next(__self: &mut Self_) -> Option<T>; }
struct Two: forget { a: Int, b: Int }
struct Refs: forget { t: &Two, i: Int }
handler HR for It<Refs, &Int> {
    once next(__self: &mut Refs) cont k { let t = __self.t; resume k(Some<&Int>(&(*t).a)) }
}
'''
    for haz, h in (('w', '        p.a = 9;\n'), ('n', '')):
        add(f'x-w-resume-shared-{haz}-loc', rs + f'''fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    with h = HR {{
        let it = Refs {{ t: &p, i: 0 }};
        let x = h.next(&mut it);
{h}        {W_USE}
    }}
}}
''')
    rss = rs.replace('let t = __self.t; resume k(Some<&Int>(&(*t).a))', 'resume k(Some<&Int>(&(*__self).i))')
    add('x-w-resume-referent-loc', rss + f'''fn first[h: It<Refs, &Int>](p: &Two) -> Option<&Int> {{
    let it = Refs {{ t: p, i: 0 }};
    h.next(&mut it)
}}
fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    with h = HR {{
        let x = first[h](&p);
        {W_USE}
    }}
}}
''')
    # a shared receiver `__self: &Self_`
    sh = '''effect Get<Self_, T> { tail op get(__self: &Self_) -> Option<T>; }
struct Two: forget { a: Int, b: Int }
struct Refs: forget { t: &Two, i: Int }
handler G for Get<Refs, &Int> {
    tail get(__self: &Refs) { let t = __self.t; Some<&Int>(&(*t).a) }
}
canon Get<Refs, &Int> = G;
'''
    for haz, h in (('w', '        p.a = 9;\n'), ('n', '')):
        add(f'x-w-shared-recv-{haz}-loc', sh + f'''fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    with h = canon Get<Refs, &Int> {{
        let it = Refs {{ t: &p, i: 0 }};
        let x = h.get(&it);
{h}        {W_USE}
    }}
}}
''')
    shi = sh.replace('let t = __self.t; Some<&Int>(&(*t).a)', 'Some<&Int>(&(*__self).i)')
    add('x-w-shared-recv-referent-loc', shi + f'''fn first[h: Get<Refs, &Int>](p: &Two) -> Option<&Int> {{
    let it = Refs {{ t: p, i: 0 }};
    h.get(&it)
}}
fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    with h = canon Get<Refs, &Int> {{
        let x = first[h](&p);
        {W_USE}
    }}
}}
''')
    # two borrow parameters: the item from the second's referent
    tp = '''effect Two2<Self_, T> { tail op pick(__self: &mut Self_, o: &Self_) -> Option<T>; }
struct Two: forget { a: Int, b: Int }
struct Refs: forget { t: &Two, i: Int }
handler P2 for Two2<Refs, &Int> {
    tail pick(__self: &mut Refs, o: &Refs) { let t = o.t; Some<&Int>(&(*t).a) }
}
canon Two2<Refs, &Int> = P2;
'''
    for haz, h in (('w', '        q.a = 9;\n'), ('n', '')):
        add(f'x-w-two-params-{haz}-loc', tp + f'''fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    let q = Two {{ a: 5, b: 6 }};
    with h = canon Two2<Refs, &Int> {{
        let it = Refs {{ t: &p, i: 0 }};
        let x = {{ let o = Refs {{ t: &q, i: 0 }}; h.pick(&mut it, &o) }};
{h}        {W_USE}
    }}
}}
''')
    # an `&mut` reached past the shared borrow
    mp = '''effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
struct Two: forget { a: Int, b: Int }
struct MH: forget { m: &mut Two }
struct RM: forget { t: &MH, i: Int }
handler Iter__RM for Iter<RM, &Int> {
    tail next(__self: &mut RM) { let t = __self.t; Some<&Int>(&(*(*t).m).a) }
}
canon Iter<RM, &Int> = Iter__RM;
'''
    for haz, h in (('w', '    (*mh.m).a = 9;\n'), ('n', '')):
        add(f'x-w-mut-past-shared-{haz}-loc', mp + f'''fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    let mh = MH {{ m: &mut p }};
    let x = with h = canon Iter<RM, &Int> {{
        let it = RM {{ t: &mh, i: 0 }};
        h.next(&mut it)
    }};
{h}    {W_USE}
}}
''')
    # deeper shared chain
    dp = '''effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
struct Two: forget { a: Int, b: Int }
struct R1: forget { t: &Two }
struct R2: forget { t: &R1, i: Int }
handler Iter__R2 for Iter<R2, &Int> {
    tail next(__self: &mut R2) { let t = __self.t; let u = (*t).t; Some<&Int>(&(*u).a) }
}
canon Iter<R2, &Int> = Iter__R2;
'''
    for haz, h in (('w', '    p.a = 9;\n'), ('n', '')):
        add(f'x-w-deep-chain-{haz}-ret', dp + f'''fn first[h: Iter<R2, &Int>](p: &Two) -> Option<&Int> {{
    let r1 = R1 {{ t: p }};
    let it = R2 {{ t: &r1, i: 0 }};
    h.next(&mut it)
}}
fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    let x = with h = canon Iter<R2, &Int> {{ first[h](&p) }};
{h}    {W_USE}
}}
''')
    # the generic consumer of R-iter-unlent-referent-through-call, with a shared item, then a write
    gc = W_HEAD + W_CANON + '''fn first<I, T>[it: Iter<I, T> row {diverge}](i: I) -> Option<T> {
    let j = i;
    let r = it.next(&mut j);
    destroy j;
    r
}
'''
    for haz, h in (('w', '    p.a = 9;\n'), ('n', '')):
        add(f'x-w-generic-first-{haz}-loc', gc + f'''fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    let x = with it = canon Iter<Refs, &Int> {{ first<Refs, &Int>[it](Refs {{ t: &p, i: 7 }}) }};
{h}    {W_USE}
}}
''')
    # an item as a value parameter instantiated at a borrow, handed back (decision 4094's neighbour)
    vp = '''effect Use<Self_> { tail op use_(__self: &mut Self_, x: Self_) -> Self_; }
handler UG<T> for Use<T> { tail use_(__self: &mut T, x: T) { x } }
canon<T> Use<T> = UG<T>;
struct B: forget { n: Int }
'''
    for haz, h in (('w', '    b.n = 9;\n'), ('n', '')):
        add(f'x-w-value-param-{haz}-loc', vp + f'''fn main() -> Int {{
    let b = B {{ n: 3 }};
    let c = B {{ n: 5 }};
    let r = with h = canon Use<&B> {{ let s = &c; h.use_(&mut s, &b) }};
{h}    r.n
}}
''')
    # what the receiver's referent holds, a borrow that is then replaced by the clause
    sw = W_HEAD + '''handler SW for Iter<Refs, &Int> {
    tail next(__self: &mut Refs) { let t = __self.t; __self.t = __self.t; Some<&Int>(&(*t).a) }
}
canon Iter<Refs, &Int> = SW;
'''
    add('x-w-receiver-rewritten-w-loc', sw + f'''fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    let x = with h = canon Iter<Refs, &Int> {{
        let it = Refs {{ t: &p, i: 0 }};
        h.next(&mut it)
    }};
    p.a = 9;
    {W_USE}
}}
''')
    # the receiver's referent is re-pointed after the pull: the item keeps the old loan
    for haz, h in (('w', '    p.a = 9;\n'), ('n', '')):
        add(f'x-w-repoint-{haz}-loc', W_HEAD + W_CANON + f'''fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    let q = Two {{ a: 5, b: 6 }};
    with h = canon Iter<Refs, &Int> {{
        let it = Refs {{ t: &p, i: 0 }};
        let x = h.next(&mut it);
        it.t = &q;
{h.replace('    ', '        ', 1)}        {W_USE}
    }}
}}
''')
    # a `keep` borrow parameter stored into the receiver's referent, then read back out of it
    kp = '''effect KI<Self_, T> { tail op next(__self: &mut Self_, x: keep &Two) -> Option<T>; }
struct Two: forget { a: Int, b: Int }
struct Refs: forget { t: &Two, i: Int }
handler K for KI<Refs, &Int> {
    tail next(__self: &mut Refs, x: &Two) { __self.t = x; let t = __self.t; Some<&Int>(&(*t).a) }
}
canon KI<Refs, &Int> = K;
'''
    for haz, h in (('w', '    q.a = 9;\n'), ('n', '')):
        add(f'x-w-keep-{haz}-loc', kp + f'''fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    let q = Two {{ a: 5, b: 6 }};
    let it = Refs {{ t: &p, i: 0 }};
    let x = with h = canon KI<Refs, &Int> {{ h.next(&mut it, &q) }};
{h}    {W_USE}
}}
''')
    # a callback parameter whose result is the item
    cb = '''effect CB<Self_, T> { tail op next(__self: &mut Self_, f: fn() -> T) -> Option<T>; }
struct Two: forget { a: Int, b: Int }
struct Refs: forget { t: &Two, i: Int }
handler C for CB<Refs, &Int> {
    tail next(__self: &mut Refs, f: fn() -> &Int) { Some<&Int>(f()) }
}
canon CB<Refs, &Int> = C;
'''
    for haz, h in (('w', '    q.a = 9;\n'), ('n', '')):
        add(f'x-w-callback-item-{haz}-loc', cb + f'''fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    let q = Two {{ a: 5, b: 6 }};
    let it = Refs {{ t: &p, i: 0 }};
    let x = with h = canon CB<Refs, &Int> {{ h.next(&mut it, || -> &Int {{ &q.a }}) }};
{h}    {W_USE}
}}
''')
    # the referent's held borrow re-pointed at a clause local before the read (R-Store)
    rl = W_HEAD + '''handler RL for Iter<Refs, &Int> {
    tail next(__self: &mut Refs) { let z = Two { a: 7, b: 8 }; __self.t = &z; let t = __self.t; Some<&Int>(&(*t).a) }
}
canon Iter<Refs, &Int> = RL;
'''
    add('x-w-store-local-n-loc', rl + f'''fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    let it = Refs {{ t: &p, i: 0 }};
    let x = with h = canon Iter<Refs, &Int> {{ h.next(&mut it) }};
    {W_USE}
}}
''')
    # a self-referential receiver: the referent holds a borrow of itself
    sr = '''effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
struct Two: forget { a: Int, b: Int }
struct SR: forget { t: &Two, own: Two }
handler SRH for Iter<SR, &Int> {
    tail next(__self: &mut SR) { __self.t = &(*__self).own; let t = __self.t; Some<&Int>(&(*t).a) }
}
canon Iter<SR, &Int> = SRH;
'''
    add('x-w-self-ref-store-n-ret', sr + f'''fn first[h: Iter<SR, &Int>](p: &Two) -> Option<&Int> {{
    let it = SR {{ t: p, own: Two {{ a: 7, b: 8 }} }};
    h.next(&mut it)
}}
fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    let x = with h = canon Iter<SR, &Int> {{ first[h](&p) }};
    {W_USE}
}}
''')
    # an unlent clause storing what the referent holds into its handler's state, read by a later pull
    add('x-w-state-store-h-loc', US1)
    return out


US1 = '''effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
struct Two: forget { a: Int, b: Int }
struct Refs: forget { t: &Two, i: Int }
handler HS(mut s: &Two) for Iter<Refs, &Int> {
    tail next(__self: &mut Refs) { let t = __self.t; let old = self.s; self.s = t; Some<&Int>(&(*old).a) }
}
fn main() -> Int {
    let z = Two { a: 1, b: 2 };
    let p = Two { a: 3, b: 4 };
    let q = Two { a: 5, b: 6 };
    with h = HS(&z) {
        let x = { let it = Refs { t: &p, i: 0 }; h.next(&mut it) };
        p.a = 9;
        let y = { let it2 = Refs { t: &q, i: 0 }; h.next(&mut it2) };
        match y { Some(r) => *r, None => 0 }
    }
}
'''

NK1 = '''use std::iter::{Iterator};

struct Two: forget {
    a: Int,
    b: Int,
}

effect Keep {
    fn put(x: keep &Two);
    fn get() -> Int;
}

handler K(mut s: &Two) for Keep {
    fn put(x) {
        self.s = x
    }

    fn get() {
        self.s.a
    }
}

struct C: forget {
    t: &Two,
    i: usize,
}

impl Iterator for C {
    type Item = Int;

    fn next(&mut self) -> Option<Int> with Keep {
        let t = self.t;
        put(t);
        None
    }
}

fn main() -> Int {
    let z = Two { a: 1, b: 2 };
    let p = Two { a: 3, b: 4 };
    with K(&z) {
        {
            let it = C { t: &p, i: 0 };
            let x = it.next();
        };
        p.a = 9;
        get()
    }
}
'''


# ---------------------------------------------------------------------------------------------------
# The clause-parameter read route found by this hunt (holes/): `read_origins` takes a value read out of
# any clause parameter's referent to hold what it holds (the frame), in every clause. Each channel a
# clause hands a value out through (declared result origins, `{self}`, a store through an `&mut`
# parameter, handler state, a `resume` value, an undeclared lent result as control) x each read path.
# ---------------------------------------------------------------------------------------------------

CR_TYPES = '''struct Two: forget { a: Int, b: Int }
struct Holder: forget { t: &Two, o: Option<&Two> }
struct Holder2: forget { w: &Holder }
struct Slot: forget { r: &Two }
'''

# (holder type, how main makes it from `&p` (statements, the holder's name), the clause's read of
# `t: &Two` out of parameter `h`)
CR_PATHS = {
    'fld': ('Holder', 'let h = Holder { t: &p, o: None<&Two> };', 'let t = (*h).t;'),
    'alias': ('Holder', 'let h = Holder { t: &p, o: None<&Two> };', 'let hh = h; let t = (*hh).t;'),
    'deep': ('Holder2', 'let h0 = Holder { t: &p, o: None<&Two> }; let h = Holder2 { w: &h0 };',
             'let w = (*h).w; let t = (*w).t;'),
    'opt': ('Holder', 'let h = Holder { t: &q, o: Some<&Two>(&p) };',
            'let t = match (*h).o { Some(x) => x, None => (*h).t };'),
    'mutp': ('&mut', 'let h = Holder { t: &p, o: None<&Two> };', 'let t = (*h).t;'),
}


def clause_routes():
    out = []

    def add(rid, prog, note=''):
        out.append((rid, prog, '.w', note))

    for pname, (hty, mk, read) in CR_PATHS.items():
        pty = '&mut Holder' if hty == '&mut' else f'&{hty}'
        arg = '&mut h' if hty == '&mut' else '&h'
        for haz in 'wn':
            w = '    p.a = 9;\n' if haz == 'w' else ''
            wi = w.replace('    ', '        ', 1)
            # declared result origins naming another parameter
            add(f'xc-decl-d-{pname}-{haz}', CR_TYPES + f'''effect Get {{ tail op get(h: {pty}, d: &Two) -> &{{d}} Int; }}
handler G for Get {{
    tail get(h: {pty}, d: &Two) {{ {read} &(*t).a }}
}}
fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    let q = Two {{ a: 5, b: 6 }};
    let z = Two {{ a: 7, b: 8 }};
    let r = with g = G {{
        {mk}
        g.get({arg}, &z)
    }};
{w}    *r
}}
''')
            # declared `{self}`
            add(f'xc-decl-self-{pname}-{haz}', CR_TYPES + f'''effect Get {{ tail op get(h: {pty}) -> &{{self}} Int; }}
handler G(n: Int) for Get {{
    tail get(h: {pty}) {{ {read} &(*t).a }}
}}
fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    let q = Two {{ a: 5, b: 6 }};
    {mk}
    with g = G(1) {{
        let r = g.get({arg});
{wi}        *r
    }}
}}
''')
            # a store through an `&mut` parameter without `keep`
            add(f'xc-store-nokeep-{pname}-{haz}', CR_TYPES + f'''effect Put {{ tail op put(h: {pty}, out: &mut Slot) -> Unit; }}
handler P for Put {{
    tail put(h: {pty}, out: &mut Slot) {{ {read} (*out).r = t; }}
}}
fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    let q = Two {{ a: 5, b: 6 }};
    let z = Two {{ a: 7, b: 8 }};
    let s = Slot {{ r: &z }};
    with g = P {{
        {mk}
        g.put({arg}, &mut s)
    }};
{w}    (*s.r).a
}}
''')
            # control: the same store with `keep`
            add(f'xc-store-keep-{pname}-{haz}', CR_TYPES + f'''effect Put {{ tail op put(h: keep {pty}, out: &mut Slot) -> Unit; }}
handler P for Put {{
    tail put(h: {pty}, out: &mut Slot) {{ {read} (*out).r = t; }}
}}
fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    let q = Two {{ a: 5, b: 6 }};
    let z = Two {{ a: 7, b: 8 }};
    let s = Slot {{ r: &z }};
    with g = P {{
        {mk}
        g.put({arg}, &mut s)
    }};
{w}    (*s.r).a
}}
''')
            # into handler state, read back by another op
            add(f'xc-state-{pname}-{haz}', CR_TYPES + f'''effect Put {{ tail op put(h: {pty}) -> Unit; tail op peek() -> Int; }}
handler P(mut s: Slot) for Put {{
    tail put(h: {pty}) {{ {read} self.s.r = t; }}
    tail peek() {{ (*self.s.r).a }}
}}
fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    let q = Two {{ a: 5, b: 6 }};
    let z = Two {{ a: 7, b: 8 }};
    {mk}
    with g = P(Slot {{ r: &z }}) {{
        g.put({arg});
{wi}        g.peek()
    }}
}}
''')
            # a `resume` value under declared origins
            add(f'xc-resume-decl-d-{pname}-{haz}', CR_TYPES + f'''effect Get {{ once op get(h: {pty}, d: &Two) -> &{{d}} Int; }}
handler G for Get {{
    once get(h: {pty}, d: &Two) cont k {{ {read} resume k(&(*t).a) }}
}}
fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    let q = Two {{ a: 5, b: 6 }};
    let z = Two {{ a: 7, b: 8 }};
    let r = with g = G {{
        {mk}
        g.get({arg}, &z)
    }};
{w}    *r
}}
''')
            # control: a lent result with no declared origins (it may borrow the frame)
            add(f'xc-lent-nodecl-{pname}-{haz}', CR_TYPES + f'''effect Get {{ tail op get(h: {pty}) -> &Int; }}
handler G for Get {{
    tail get(h: {pty}) {{ {read} &(*t).a }}
}}
fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    let q = Two {{ a: 5, b: 6 }};
    {mk}
    let r = with g = G {{ g.get({arg}) }};
{w}    *r
}}
''')
    # the variant node of what a parameter's referent holds, under declared origins naming another
    add('xc-decl-d-variant-w', '''struct OH: forget { o: &Option<Int> }
effect Get { tail op get(h: &OH, d: &Int) -> &{d} Int; }
handler G for Get {
    tail get(h: &OH, d: &Int) { let o = (*h).o; match &*o { Some(v) => v, None => d } }
}
fn main() -> Int {
    let o = Some<Int>(3);
    let z = 7;
    let r = with g = G { let h = OH { o: &o }; g.get(&h, &z) };
    o = None<Int>;
    *r
}
''')
    add('xc-decl-d-variant-n', '''struct OH: forget { o: &Option<Int> }
effect Get { tail op get(h: &OH, d: &Int) -> &{d} Int; }
handler G for Get {
    tail get(h: &OH, d: &Int) { let o = (*h).o; match &*o { Some(v) => v, None => d } }
}
fn main() -> Int {
    let o = Some<Int>(3);
    let z = 7;
    let r = with g = G { let h = OH { o: &o }; g.get(&h, &z) };
    *r
}
''')
    # a value that becomes the `with`'s: `abort` in a tail clause
    for haz, h in (('w', '    p.a = 9;\n'), ('n', '')):
        add(f'xc-abort-{haz}', CR_TYPES + f'''effect Get {{ fallible op get(h: &Holder) -> Int; }}
handler G for Get {{
    fallible get(h: &Holder) {{ let t = (*h).t; abort(&(*t).a) }}
}}
fn main() -> Int {{
    let p = Two {{ a: 3, b: 4 }};
    let r = with g = G {{
        let h = Holder {{ t: &p, o: None<&Two> }};
        let n = g.get(&h);
        &p.b
    }};
{h}    *r
}}
''')
    # an Iterator clause handing what its referent holds to a nested `keep` op of a stateful handler
    out.append(('xc-nested-keep-h', NK1, '.weir', ''))
    return out
