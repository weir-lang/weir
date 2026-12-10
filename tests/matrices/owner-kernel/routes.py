#!/usr/bin/env python3
"""Owner-backing hunt generator (round r6700, OwnerAttempt, rule 42).

Matrix: how the backing runs (use) x backing variant x extent x route. The hand-written probes in
`hand/` (routes the matrix does not span: a `Pool` an op hands out of handler state by value in an
`Option`, which R-HandOut closes) are emitted as `hand-<file>`.

Subject rules: R-BoundSupply R-Conform R-Dyn R-Envelope R-Escape R-GroundCharge R-HandOut R-Residual R-SharedState

usage: routes.py --emit DIR (writes DIR/owner-kernel-<row>.w); `just matrices owner-kernel` checks every program and
runs the monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt). Results history:
spikes/owner-kernel/hunt/.
"""
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))

BACKINGS = {
    # name: (alloc body, free body, which slot misbehaves)
    'apoke': ('poke(1); up.alloc(l)', 'up.free(m)', 'alloc'),
    'aloop': ('loop {}', 'up.free(m)', 'alloc'),
    'fpoke': ('up.alloc(l)', 'poke(1); up.free(m)', 'free'),
    'floop': ('up.alloc(l)', 'loop {}', 'free'),
    'clean': ('up.alloc(l)', 'up.free(m)', None),
}

KINDS = {
    'arena': 'Arena',
    'tracked': 'Tracked',
    'pool': 'Pool[Int]',
}

ALLOC_USES = {'new', 'allocref', 'leakref', 'token', 'gennew'}
FREE_USES = {'destroy', 'genfree', 'glue', 'gluealloc'}
USES_OF = {
    'arena': ['new', 'allocref', 'leakref', 'token', 'destroy', 'glue'],
    'tracked': ['new', 'allocref', 'token', 'destroy', 'glue'],
    'pool': ['gennew', 'genfree', 'destroy', 'glue'],
}
MOVING = {'destroy', 'glue', 'gluealloc'}


def backings_for(use):
    if use in ALLOC_USES or use == 'gluealloc':
        return ['apoke', 'aloop', 'clean']
    return ['fpoke', 'floop', 'clean']


def make(kind, b, x):
    """Statements making owner x over backing capability b."""
    mk = {'arena': 'arena', 'tracked': 'tracked_arena', 'pool': 'pool'}[kind]
    return f'let {x} = {mk}[{b}]();'


def prime(kind, use, x):
    """Give the owner a chunk outside the extent, so its release calls `free`."""
    if use in ALLOC_USES or use == 'gluealloc':
        return ''
    if kind == 'pool':
        return f' let {x}g = gen_new({x}, 0);'
    return f' let {x}p = alloc_ref({x}, S {{ v: 0 }});'


DESTRUCT_KINDS = {'tracked', 'pool'}


def use_code(kind, use, P, mode):
    """Code (statements ending in ';') using owner place P. mode: own|mut|field|state.
    `with` activation needs an owning binder (W-Parse/W-Name through `*m`, `h.a`);
    an owner cannot be moved out of a field or out of `&mut`/`self` in a clause (W-Move)."""
    if use in MOVING and mode not in ('own',):
        return None
    if use in ('new', 'token') and mode not in ('own', 'cap'):
        return None
    if use == 'new':
        c = f'with {P} {{ let v = new[{P}.alloc] S {{ v: 1 }}; forget v }};'
    elif use == 'allocref':
        c = f'let q = alloc_ref({P}, S {{ v: 1 }});'
    elif use == 'leakref':
        c = f'let q = leak_ref({P}, S {{ v: 1 }});'
    elif use == 'token':
        c = f'let t = with {P} {{ tk[{P}.alloc]() }};'
    elif use == 'gennew':
        c = f'let g = gen_new({P}, 1);'
    elif use == 'genfree':
        c = f'let g = gen_new({P}, 1); let hh = with pa = CatchPanic() {{ gen_free[pa]({P}, g) }};'
    elif use == 'destroy':
        c = f'destroy {P};'
    elif use in ('glue', 'gluealloc'):
        c = f'let gg = G {{ a: {P} }}; destroy gg;'
    else:
        raise KeyError(use)
    if kind in DESTRUCT_KINDS and use not in MOVING:
        if mode == 'own':
            c += f' destroy {P};'
        elif mode == 'field':
            c += ' destroy h;'
    return c


def prelude(bk, kind, use, bound_decls):
    a, f, _ = BACKINGS[bk]
    T = KINDS[kind]
    glue_body = '()'
    if use == 'gluealloc':
        glue_body = 'let q = alloc_ref(self.a, S { v: 1 }); ()'
    s = ['struct S: forget { v: Int }',
         'extern "C" fn poke(a: Int) -> Int { a }',
         f'handler Bk[up: Alloc] for Alloc region up {{ tail alloc(l: Layout) {{ {a} }} tail free(m: Mem[_]) {{ {f} }} tail resize(m: &mut Mem[_], l: Layout) {{ up.resize(m, l) }} }}',
         'handler CatchPanic for Panic { raise panic(m: Str) { 0 } }',
         'fn tk[c: Alloc]() -> Int { let v = new[c] S { v: 1 }; destroy v; 1 }',
         f'struct G: destruct {{ a: {T} }} drop {{ {glue_body} }}',
         f'struct HA: {"destruct" if kind in DESTRUCT_KINDS else "forget"} {{ a: {T} }}',
         f'struct HB: {"destruct" if kind in DESTRUCT_KINDS else "forget"} {{ h: HA }}']
    s += bound_decls
    return '\n'.join(s)


BOUNDS = {
    'free': (['Free'], ['heap', 'block']),
    'alloc': (['Alloc'], ['heap', 'block', 'halt']),
    'rt': None,
}


def bound_of(bname, extra=()):
    """Return (decls, with-clause expression)."""
    if BOUNDS[bname] is None:
        return [], 'realtime'
    names, ground = BOUNDS[bname]
    names = names + [e for e in extra if e not in names]
    return [f'limit bx = names only {{{", ".join(names)}}} ground {{{", ".join(ground)}}};'], 'bx'


WIDE = 'limit bw = names only {Alloc, Free} ground {heap, block, halt, foreign, diverge};'

MAIN_HEAD = 'fn main[pr: Process, al: Alloc, fr: Free]() -> Unit {\n    with s = Bk[al] {\n'
MAIN_TAIL = '\n        pr.abort()\n    }\n}\n'


def mk_main(body):
    head = MAIN_HEAD if 'destroy[fr]' in body else MAIN_HEAD.replace(', fr: Free', '')
    return head + '        ' + body + MAIN_TAIL


def setup(kind, use):
    return make(kind, 's', 'a') + prime(kind, use, 'a')


def cases():
    """Yield (name, meta, source)."""
    for kind, uses in USES_OF.items():
        T = KINDS[kind]
        for use in uses:
            for bk in backings_for(use):
                for name, meta, src in per_use(kind, T, use, bk):
                    meta.update(kind=kind, use=use, backing=bk)
                    yield name, meta, src
    for kind, use in (('arena', 'allocref'), ('arena', 'leakref'), ('tracked', 'allocref'), ('pool', 'gennew'), ('pool', 'genfree')):
        for bk in backings_for(use):
            for name, meta, src in push(kind, KINDS[kind], use, bk):
                meta.update(kind=kind, use=use, backing=bk, push=True)
                yield name, meta, src


def push(kind, T, use, bk):
    """Iteration 2: a callback argument of a `terminal` op that carries an owner's backing."""
    S = setup(kind, use)
    tag = f'{kind}-{use}-{bk}'
    cap = use_code(kind, use, 'a', 'cap')
    mut = use_code(kind, use, '*m', 'mut')
    die = 'effect Die { terminal op die(f: fn() -> Int) -> !; }'
    fail = 'handler Fail[pr: Process] for Die { terminal die(f: fn() -> Int) { let x = f(); pr.abort() } }'

    def P(extra, body):
        return prelude(bk, kind, use, []) + '\n' + extra + '\n' + mk_main(body)
    ex = 'terminal-cb'
    yield f'{ex}-midmut-{tag}', dict(extent=ex, route='callback captures &mut param of a fn holding the Die capability'), P(f'{die}\n{fail}\nfn mid[f: Die](m: &mut {T}) -> Unit {{ f.die(|| -> Int {{ {mut} 1 }}) }}', S + ' with f = Fail[pr] { mid[f](&mut a) };')
    yield f'{ex}-midmut2-{tag}', dict(extent=ex, route='callback captures &mut param, two calls'), P(f'{die}\n{fail}\nfn mid[f: Die](m: &mut {T}) -> Unit {{ f.die(|| -> Int {{ {mut} 1 }}) }}\nfn top[f: Die](m: &mut {T}) -> Unit {{ mid[f](m) }}', S + ' with f = Fail[pr] { top[f](&mut a) };')
    yield f'{ex}-nested-{tag}', dict(extent=ex, route='callback captures a closure that captures the owner'), P(f'{die}\n{fail}', S + f' let g = || -> Int {{ {cap} 1 }}; with f = Fail[pr] {{ f.die(|| -> Int {{ g() }}) }};')
    yield f'{ex}-viacall-{tag}', dict(extent=ex, route='clause hands the callback to a helper fn'), P(f'{die}\nfn call(f: fn() -> Int) -> Int {{ f() }}\nhandler Fail[pr: Process] for Die {{ terminal die(f: fn() -> Int) {{ let x = call(f); pr.abort() }} }}', S + f' with f = Fail[pr] {{ f.die(|| -> Int {{ {cap} 1 }}) }};')
    yield f'{ex}-cbparam-{tag}', dict(extent=ex, route='closure passed through a fn callback param, then to the op'), P(f'{die}\n{fail}\nfn mid[f: Die](k: fn() -> Int) -> Unit {{ f.die(k) }}', S + f' with f = Fail[pr] {{ mid[f](|| -> Int {{ {cap} 1 }}) }};')
    yield f'{ex}-dyn-{tag}', dict(extent=ex, route='dyn box capturing the owner, called in the clause'), P('effect Die { terminal op die(f: &Box[_] dyn fn() -> Int) -> !; }\nhandler Fail[pr: Process] for Die { terminal die(f: &Box[_] dyn fn() -> Int) { let x = f(); pr.abort() } }', S + f' let g = dyn[al] || -> Int {{ {cap} 1 }}; with f = Fail[pr] {{ f.die(&g) }};')
    yield f'{ex}-env-{tag}', dict(extent=ex, route='callback with an envelope'), P('limit tm = names only {} ground {heap, block, halt};\neffect Die { terminal op die(f: fn() -> Int within tm) -> !; }\nhandler Fail[pr: Process] for Die { terminal die(f: fn() -> Int within tm) { let x = f(); pr.abort() } }', S + f' with f = Fail[pr] {{ f.die(|| -> Int {{ {cap} 1 }}) }};')
    yield f'{ex}-bounded-{tag}', dict(extent='closure.nodiverge', route='callback capture to a fn bounded names {Alloc} ground without diverge'), P('limit tm = names only {Alloc} ground {heap, block, halt, foreign};\nfn callee(f: fn() -> Int) -> Int within tm { f() }', S + f' let r = callee(|| -> Int {{ {cap} 1 }});')


def per_use(kind, T, use, bk):
    S = setup(kind, use)
    tag = f'{kind}-{use}-{bk}'
    own = use_code(kind, use, 'a', 'own')
    mut = use_code(kind, use, '*m', 'mut')
    fld = use_code(kind, use, 'h.a', 'field')
    fld2 = use_code(kind, use, 'h.h.a', 'field')
    st = use_code(kind, use, 'self.a', 'state')
    cap = use_code(kind, use, 'a', 'cap')
    FIN = ' finally { let x = self.a; destroy x }' if kind in DESTRUCT_KINDS else ''

    def fd(code):
        return f'match h {{ HA(a) => {{ {code} 1 }} }}'

    def fd2(code):
        return f'match hb {{ HB(h) => match h {{ HA(a) => {{ {code} 1 }} }} }}'
    # An owner field is a place (`h.a`) only of a homed struct, and an owned struct handed by
    # value is R-Escape at the call: the field routes take the struct apart instead.
    fld = fld2 = None

    def P(decls, extra_decls, main_body):
        return prelude(bk, kind, use, decls) + '\n' + extra_decls + '\n' + mk_main(main_body)

    # ---- extent: function bounded by B ----
    for bn in BOUNDS:
        d, B = bound_of(bn)
        ex = f'fnB.{bn}'
        # in view: the bounded function makes the owner over its Alloc parameter
        body = make(kind, 'bk', 'a') + prime(kind, use, 'a') + ' ' + own
        yield f'{ex}-inview-{tag}', dict(extent=ex, route='inview'), P(d, f'fn ext[bk: Alloc]() -> Int within {B} {{ {body} 1 }}', 'let r = ext[s]();')
        yield f'{ex}-val-{tag}', dict(extent=ex, route='val'), P(d, f'fn ext(a: {T}) -> Int within {B} {{ {own} 1 }}', S + ' let r = ext(a);')
        yield f'{ex}-val2u-{tag}', dict(extent=ex, route='val2u'), P(d, f'fn ext(a: {T}) -> Int within {B} {{ {own} 1 }}\nfn mid(a: {T}) -> Int {{ ext(a) }}', S + ' let r = mid(a);')
        yield f'{ex}-val2b-{tag}', dict(extent=ex, route='val2b'), P(d, f'fn ext(a: {T}) -> Int within {B} {{ {own} 1 }}\nfn mid(a: {T}) -> Int within {B} {{ ext(a) }}', S + ' let r = mid(a);')
        if mut:
            yield f'{ex}-mut-{tag}', dict(extent=ex, route='mut'), P(d, f'fn ext(m: &mut {T}) -> Int within {B} {{ {mut} 1 }}', S + ' let r = ext(&mut a);')
            yield f'{ex}-mut2u-{tag}', dict(extent=ex, route='mut2u'), P(d, f'fn ext(m: &mut {T}) -> Int within {B} {{ {mut} 1 }}\nfn mid(m: &mut {T}) -> Int {{ ext(m) }}', S + ' let r = mid(&mut a);')
            yield f'{ex}-mut2b-{tag}', dict(extent=ex, route='mut2b'), P(d, f'fn ext(m: &mut {T}) -> Int within {B} {{ {mut} 1 }}\nfn mid(m: &mut {T}) -> Int within {B} {{ ext(m) }}', S + ' let r = mid(&mut a);')
        if fld:
            yield f'{ex}-field-{tag}', dict(extent=ex, route='field'), P(d, f'fn ext(h: HA) -> Int within {B} {{ {fld} 1 }}', S + ' let r = ext(HA { a: a });')
            yield f'{ex}-field2-{tag}', dict(extent=ex, route='field2'), P(d, f'fn ext(h: HB) -> Int within {B} {{ {fld2} 1 }}', S + ' let r = ext(HB { h: HA { a: a } });')
        if own:
            yield f'{ex}-fieldd-{tag}', dict(extent=ex, route='struct field, taken apart'), P(d, f'fn ext(h: HA) -> Int within {B} {{ {fd(own)} }}', S + ' let r = ext(HA { a: a });')
            yield f'{ex}-field2d-{tag}', dict(extent=ex, route='field of a field, taken apart'), P(d, f'fn ext(hb: HB) -> Int within {B} {{ {fd2(own)} }}', S + ' let r = ext(HB { h: HA { a: a } });')
            yield f'{ex}-field2d2u-{tag}', dict(extent=ex, route='field of a field via unbounded mid, taken apart'), P(d, f'fn ext(hb: HB) -> Int within {B} {{ {fd2(own)} }}\nfn mid(hb: HB) -> Int {{ ext(hb) }}', S + ' let r = mid(HB { h: HA { a: a } });')
        if use in ('destroy', 'glue', 'gluealloc'):
            arg = f'G {{ a: a }}' if use != 'destroy' else 'a'
            targ = 'G' if use != 'destroy' else T
            yield f'{ex}-generic-{tag}', dict(extent=ex, route='generic'), P(d, f'fn ext<X>(x: X) -> Int within {B} {{ destroy x; 1 }}', S + f' let r = ext<{targ}>({arg});')
            yield f'{ex}-generic2-{tag}', dict(extent=ex, route='generic2'), P(d, f'fn kill<X>(x: X) -> Unit {{ destroy x }}\nfn ext<X>(x: X) -> Int within {B} {{ kill<X>(x); 1 }}', S + f' let r = ext<{targ}>({arg});')
            yield f'{ex}-genericcb-{tag}', dict(extent=ex, route='generic-callback'), P(d, f'fn ext<X>(x: X, k: fn(X) -> Int) -> Int within {B} {{ k(x) }}', S + f' let r = ext<{targ}>({arg}, |y: {targ}| -> Int {{ destroy y; 1 }});')
        if st:
            d2, B2 = bound_of(bn, ['Op'])
            yield f'{ex}-state-{tag}', dict(extent=ex, route='state'), P(d2, f'effect Op {{ tail op go() -> Int; }}\nhandler Hs(a: {T}) for Op {{ tail go() {{ {st} 1 }}{FIN} }}\nfn ext[o: Op]() -> Int within {B2} {{ o.go() }}', S + ' with o = Hs(a) { let r = ext[o](); pr.abort() };')
            yield f'{ex}-state2-{tag}', dict(extent=ex, route='state2'), P(d2, f'effect Op {{ tail op go() -> Int; }}\nhandler Hs(a: {T}) for Op {{ tail go() {{ {st} 1 }}{FIN} }}\nfn ext[o: Op]() -> Int within {B2} {{ o.go() }}\nfn mid[o: Op]() -> Int {{ ext[o]() }}', S + ' with o = Hs(a) { let r = mid[o](); pr.abort() };')
        if use == 'token' and kind in ('arena', 'tracked'):
            yield f'{ex}-token-{tag}', dict(extent=ex, route='token'), P(d, f'fn ext[c: Alloc]() -> Int within {B} {{ let v = new[c] S {{ v: 1 }}; destroy v; 1 }}', S + ' let r = with a { ext[a.alloc]() };')
            yield f'{ex}-token2-{tag}', dict(extent=ex, route='token2'), P(d, f'fn ext[c: Alloc]() -> Int within {B} {{ let v = new[c] S {{ v: 1 }}; destroy v; 1 }}\nfn mid[c: Alloc]() -> Int {{ ext[c]() }}', S + ' let r = with a { mid[a.alloc]() };')
            yield f'{ex}-tokencallee-{tag}', dict(extent=ex, route='token, unbounded callee allocates'), P(d, f'fn ext[c: Alloc]() -> Int within {B} {{ tk[c]() }}', S + ' let r = with a { ext[a.alloc]() };')
            d2, B2 = bound_of(bn, ['Op'])
            yield f'{ex}-tokeninst-{tag}', dict(extent=ex, route='token as an instance Delta_inst, op performed in bounded fn'), P(d2, f'effect Op {{ tail op go() -> Int; }}\nhandler Ht[c: Alloc] for Op {{ tail go() {{ let v = new[c] S {{ v: 1 }}; destroy v; 1 }} }}\nfn ext[o: Op]() -> Int within {B2} {{ o.go() }}', S + ' let r = with a { with o = Ht[a.alloc] { ext[o]() } };')

    # ---- extent: within block ----
    for bn in BOUNDS:
        d, B = bound_of(bn)
        ex = f'within.{bn}'
        yield f'{ex}-inview-{tag}', dict(extent=ex, route='inview'), P(d, '', S + f' let r = within {B} {{ {own} 1 }};')
        if use not in MOVING:
            yield f'{ex}-inview-unbfn-{tag}', dict(extent=ex, route='inview-in-fn'), P(d, f'fn ext[bk: Alloc]() -> Int {{ {make(kind, "bk", "a")}{prime(kind, use, "a")} within {B} {{ {own} 1 }} }}', 'let r = ext[s]();')
        for outer, odecl, oB in (('unb', '', ''), ('wide', WIDE, ' within bw'), ('same', '', f' within {B}')):
            yield f'{ex}-val-{outer}-{tag}', dict(extent=ex, route=f'val/{outer}'), P(d + ([odecl] if odecl else []), f'fn ext(a: {T}) -> Int{oB} {{ within {B} {{ {own} 1 }} }}', S + ' let r = ext(a);')
            if mut:
                yield f'{ex}-mut-{outer}-{tag}', dict(extent=ex, route=f'mut/{outer}'), P(d + ([odecl] if odecl else []), f'fn ext(m: &mut {T}) -> Int{oB} {{ within {B} {{ {mut} 1 }} }}', S + ' let r = ext(&mut a);')
            if own:
                yield f'{ex}-field2d-{outer}-{tag}', dict(extent=ex, route=f'field2/{outer}'), P(d + ([odecl] if odecl else []), f'fn ext(hb: HB) -> Int{oB} {{ within {B} {{ {fd2(own)} }} }}', S + ' let r = ext(HB { h: HA { a: a } });')
            if use in ('destroy', 'glue', 'gluealloc'):
                arg = f'G {{ a: a }}' if use != 'destroy' else 'a'
                targ = 'G' if use != 'destroy' else T
                yield f'{ex}-generic-{outer}-{tag}', dict(extent=ex, route=f'generic/{outer}'), P(d + ([odecl] if odecl else []), f'fn ext<X>(x: X) -> Int{oB} {{ within {B} {{ destroy x; 1 }} }}', S + f' let r = ext<{targ}>({arg});')

    # ---- extent: terminal clause ----
    if bk in ('aloop', 'floop', 'clean', 'apoke'):
        ex = 'terminal'
        yield f'{ex}-val-{tag}', dict(extent=ex, route='op-arg'), P([], f'effect Die {{ terminal op die(a: {T}) -> !; }}\nhandler Fail[pr: Process] for Die {{ terminal die(a: {T}) {{ {own} pr.abort() }} }}', S + ' with f = Fail[pr] { f.die(a) };')
        if False:  # an op's `&mut Owner` parameter is unbranded: W-Type at the perform, `*m` names no region in the clause
            yield f'{ex}-mut-{tag}', dict(extent=ex, route='op-arg &mut'), P([], f'effect Die {{ terminal op die(m: &mut {T}) -> !; }}\nhandler Fail[pr: Process] for Die {{ terminal die(m: &mut {T}) {{ {mut} pr.abort() }} }}', S + ' with f = Fail[pr] { f.die(&mut a) };')
        if fld2:
            yield f'{ex}-field2-{tag}', dict(extent=ex, route='op-arg field of field'), P([], f'effect Die {{ terminal op die(h: HB) -> !; }}\nhandler Fail[pr: Process] for Die {{ terminal die(h: HB) {{ {fld2} pr.abort() }} }}', S + ' with f = Fail[pr] { f.die(HB { h: HA { a: a } }) };')
        if st:
            yield f'{ex}-state-{tag}', dict(extent=ex, route='state'), P([], f'effect Die {{ terminal op die() -> !; }}\nhandler Fail[pr: Process](a: {T}) for Die {{ terminal die() {{ {st} pr.abort() }}{FIN} }}', S + ' with f = Fail[pr](a) { f.die() };')
        if own:
            yield f'{ex}-field2d-{tag}', dict(extent=ex, route='op-arg field of field, taken apart'), P([], f'effect Die {{ terminal op die(hb: HB) -> !; }}\nhandler Fail[pr: Process] for Die {{ terminal die(hb: HB) {{ let x = {fd2(own)}; pr.abort() }} }}', S + ' with f = Fail[pr] { f.die(HB { h: HA { a: a } }) };')
        yield f'{ex}-inview-{tag}', dict(extent=ex, route='inview (handler Alloc param)'), P([], f'effect Die {{ terminal op die() -> !; }}\nhandler Fail[pr: Process, ba: Alloc] for Die {{ terminal die() {{ {make(kind, "ba", "a")}{prime(kind, use, "a")} {own} pr.abort() }} }}', 'with f = Fail[pr, s] { f.die() };')
        if use not in MOVING:
            yield f'{ex}-capture-{tag}', dict(extent=ex, route='callback capture'), P([], f'effect Die {{ terminal op die(f: fn() -> Int) -> !; }}\nhandler Fail[pr: Process] for Die {{ terminal die(f: fn() -> Int) {{ let x = f(); pr.abort() }} }}', S + f' with f = Fail[pr] {{ f.die(|| -> Int {{ {cap} 1 }}) }};')
        if use in ('destroy', 'glue', 'gluealloc'):
            arg = f'G {{ a: a }}' if use != 'destroy' else 'a'
            targ = 'G' if use != 'destroy' else T
            yield f'{ex}-generic-{tag}', dict(extent=ex, route='generic handler instance'), P([], f'effect Die<X> {{ terminal op die(x: X) -> !; }}\nhandler Fail<X>[pr: Process] for Die<X> {{ terminal die(x: X) {{ destroy x; pr.abort() }} }}', S + f' with f = Fail<{targ}>[pr] {{ f.die({arg}) }};')
            yield f'{ex}-viafn-{tag}', dict(extent=ex, route='op-arg, released by a called fn'), P([], f'fn kill(x: {targ}) -> Unit {{ destroy x }}\neffect Die {{ terminal op die(x: {targ}) -> !; }}\nhandler Fail[pr: Process] for Die {{ terminal die(x: {targ}) {{ kill(x); pr.abort() }} }}', S + f' with f = Fail[pr] {{ f.die({arg}) }};')

    # ---- extent: tail/linear/once clause performed from a bounded function ----
    for ck in ('tail', 'linear', 'once'):
        for bn in ('free', 'alloc', 'rt'):
            d, B = bound_of(bn, ['Op'])
            ex = f'clause.{ck}.{bn}'
            cont = ' cont k' if ck != 'tail' else ''
            ret = 'resume k(1)' if ck != 'tail' else '1'
            yield f'{ex}-val-{tag}', dict(extent=ex, route='op-arg'), P(d, f'effect Op {{ {ck} op go(a: {T}) -> Int; }}\nhandler Hn for Op {{ {ck} go(a: {T}){cont} {{ {own} {ret} }} }}\nfn ext[o: Op](a: {T}) -> Int within {B} {{ o.go(a) }}', S + ' let r = with o = Hn { ext[o](a) };')
            if False:  # as for `terminal`: an op's `&mut Owner` parameter is unbranded
                yield f'{ex}-mut-{tag}', dict(extent=ex, route='op-arg &mut'), P(d, f'effect Op {{ {ck} op go(m: &mut {T}) -> Int; }}\nhandler Hn for Op {{ {ck} go(m: &mut {T}){cont} {{ {mut} {ret} }} }}\nfn ext[o: Op](m: &mut {T}) -> Int within {B} {{ o.go(m) }}', S + ' let r = with o = Hn { ext[o](&mut a) };')
            if st:
                yield f'{ex}-state-{tag}', dict(extent=ex, route='state'), P(d, f'effect Op {{ {ck} op go() -> Int; }}\nhandler Hn(a: {T}) for Op {{ {ck} go(){cont} {{ {st} {ret} }}{FIN} }}\nfn ext[o: Op]() -> Int within {B} {{ o.go() }}', S + ' with o = Hn(a) { let r = ext[o](); pr.abort() };')

    # ---- extent: a `spawn_local` child inside a bounded function, retired with same-thread
    # children (decision 13272) ----

    # ---- extent: closure passed to a bounded callee / envelope / dyn ----
    if use not in MOVING:
        for bn in ('free', 'alloc', 'rt'):
            d, B = bound_of(bn)
            ex = f'closure.{bn}'
            yield f'{ex}-capture-{tag}', dict(extent=ex, route='capture (main)'), P(d, f'fn callee(f: fn() -> Int) -> Int within {B} {{ f() }}', S + f' let r = callee(|| -> Int {{ {cap} 1 }});')
            yield f'{ex}-midval-{tag}', dict(extent=ex, route='capture of by-value param in unbounded fn'), P(d, f'fn callee(f: fn() -> Int) -> Int within {B} {{ f() }}\nfn mid(a: {T}) -> Int {{ let r = callee(|| -> Int {{ {cap} 1 }}); {"destroy a; " if kind in DESTRUCT_KINDS else ""}r }}', S + ' let r = mid(a);')
            yield f'{ex}-midmut-{tag}', dict(extent=ex, route='capture of &mut param in unbounded fn'), P(d, f'fn callee(f: fn() -> Int) -> Int within {B} {{ f() }}\nfn mid(m: &mut {T}) -> Int {{ callee(|| -> Int {{ {mut} 1 }}) }}', S + ' let r = mid(&mut a);')
            ex = f'envelope.{bn}'
            yield f'{ex}-capture-{tag}', dict(extent=ex, route='capture, env, run by bounded inner'), P(d, f'fn inner(f: fn() -> Int within {B}) -> Int within {B} {{ f() }}\nfn run(f: fn() -> Int within {B}) -> Int {{ inner(f) }}', S + f' let r = run(|| -> Int {{ {cap} 1 }});')
            yield f'{ex}-direct-{tag}', dict(extent=ex, route='capture, env, run by unbounded run'), P(d, f'fn run(f: fn() -> Int within {B}) -> Int {{ f() }}', S + f' let r = run(|| -> Int {{ {cap} 1 }});')
            yield f'{ex}-midmut-{tag}', dict(extent=ex, route='capture of &mut param, env'), P(d, f'fn run(f: fn() -> Int within {B}) -> Int {{ f() }}\nfn mid(m: &mut {T}) -> Int {{ run(|| -> Int {{ {mut} 1 }}) }}', S + ' let r = mid(&mut a);')
            ex = f'dyn.{bn}'
            yield f'{ex}-capture-{tag}', dict(extent=ex, route='dyn box capture, called in bounded fn'), P(d, f'fn run(f: &Box[_] dyn fn() -> Int) -> Int within {B} {{ f() }}', S + f' let f = dyn[al] || -> Int {{ {cap} 1 }}; let r = run(&f); destroy[fr] f;')

    # ---- extent: drop glue run by a destroy in a bounded function ----
    if use in ('glue', 'gluealloc', 'destroy'):
        for bn in BOUNDS:
            d, B = bound_of(bn)
            ex = f'glue.{bn}'
            yield f'{ex}-val-{tag}', dict(extent=ex, route='struct by value'), P(d, f'fn ext(g: G) -> Int within {B} {{ destroy g; 1 }}', S + ' let r = ext(G { a: a });')
            yield f'{ex}-inview-{tag}', dict(extent=ex, route='struct made in bounded fn over Alloc param'), P(d, f'fn ext[bk: Alloc]() -> Int within {B} {{ {make(kind, "bk", "a")}{prime(kind, use, "a")} let g = G {{ a: a }}; destroy g; 1 }}', 'let r = ext[s]();')

    # ---- extent: finally ----
    for bn in BOUNDS:
        d, B = bound_of(bn, ['Nop'])
        ex = f'finally.{bn}'
        nop = 'effect Nop { tail op nop() -> Unit; }'
        yield f'{ex}-installed-{tag}', dict(extent=ex, route='state, handler installed in bounded fn'), P(d, f'{nop}\nhandler K(a: {T}) for Nop {{ tail nop() {{ () }} finally {{ let a = self.a; {own} () }} }}\nfn ext(a: {T}) -> Int within {B} {{ with k = K(a) {{ k.nop() }}; 1 }}', S + ' let r = ext(a);')
        yield f'{ex}-within-{tag}', dict(extent=ex, route='state, within in finally'), P(d, f'{nop}\nhandler K(a: {T}) for Nop {{ tail nop() {{ () }} finally {{ let a = self.a; within {B} {{ {own} () }} }} }}', S + ' with k = K(a) { k.nop() };')


def programs():
    out = {}
    for item in cases():
        if item is None:
            continue
        name, meta, src = item
        if src is None or 'None' in src:
            continue
        out[name + '.w'] = src
    hand = os.path.join(HERE, 'hand')
    for x in sorted(os.listdir(hand)):
        if x.endswith('.w'):
            with open(os.path.join(hand, x)) as fh:
                out[f'hand-{x}'] = fh.read()
    return out


def main():
    if len(sys.argv) != 3 or sys.argv[1] != '--emit':
        sys.exit('usage: routes.py --emit DIR')
    os.makedirs(sys.argv[2], exist_ok=True)
    for row, src in programs().items():
        with open(os.path.join(sys.argv[2], 'owner-kernel-' + row), 'w') as fh:
            fh.write(src)


if __name__ == '__main__':
    main()
