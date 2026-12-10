#!/usr/bin/env python3
"""H4 routes (prefix h4-): a bounded extent destroying values of a type parameter, whose
instance's glue runs inside the bound while its reach is charged where the parameter is
instantiated (decision 6841).

Glue (`g`): F calls a row-less extern (`foreign`), L loops, IO calls an extern `with { io }`, Q
runs nothing (an accepted neighbour). Bound `soft` = names only {Free} ground {heap, block}.
"""

GLUE = {
    "F": 'extern "C" fn poke(a: Int) -> Int { a }\nstruct D: destruct { n: Int } drop { poke(self.n); () }',
    "L": "struct D: destruct { n: Int } drop { loop { } }",
    "IO": 'extern "C" fn wr(a: Int) -> Int with { io } { a }\nstruct D: destruct { n: Int } drop { wr(self.n); () }',
    "Q": "struct D: destruct { n: Int } drop { () }",
}
probes = {}


def add(name, route, src):
    probes[name] = (route, src.strip() + "\n")


SOFT = "limit soft = names only {Free} ground {heap, block};"
MK = "D { n: 1 }"
for g, items in GLUE.items():
    # The callee bounded, instantiated with the concrete type.
    add(f"h4-direct-{g}-S", "a bounded generic rt<U> destroys its U; main calls rt<D>",
        f"""{items}
{SOFT}
fn rt<U>(s: U) -> Int within soft {{ destroy s; 1 }}
fn main() -> Int {{ rt<D>({MK}) }}""")
    add(f"h4-callee-{g}-S", "a bounded generic rt<U> hands its U to an unbounded kill<U> that destroys it",
        f"""{items}
{SOFT}
fn kill<V>(x: V) -> Unit {{ destroy x }}
fn rt<U>(s: U) -> Int within soft {{ kill<U>(s); 1 }}
fn main() -> Int {{ rt<D>({MK}) }}""")
    add(f"h4-field-{g}-S", "a bounded generic rt<U> destroys a W<U> holding its U",
        f"""{items}
{SOFT}
struct W<T>: destruct {{ x: T }}
fn rt<U>(s: W<U>) -> Int within soft {{ destroy s; 1 }}
fn main() -> Int {{ rt<D>(W<D> {{ x: {MK} }}) }}""")
    add(f"h4-option-{g}-S", "a bounded generic rt<U> destroys an Option<U>",
        f"""{items}
{SOFT}
fn rt<U>(s: Option<U>) -> Int within soft {{ destroy s; 1 }}
fn main() -> Int {{ rt<D>(Some<D>({MK})) }}""")
    add(f"h4-nested-arg-{g}-S", "main calls the bounded rt<W<D>>, W's field D",
        f"""{items}
{SOFT}
struct W<T>: destruct {{ x: T }}
fn rt<U>(s: U) -> Int within soft {{ destroy s; 1 }}
fn main() -> Int {{ rt<W<D>>(W<D> {{ x: {MK} }}) }}""")
    add(f"h4-two-unbounded-{g}-S", "an unbounded generic g<T> calls the bounded rt<T>; main calls g<D>",
        f"""{items}
{SOFT}
fn rt<U>(s: U) -> Int within soft {{ destroy s; 1 }}
fn g<T>(x: T) -> Int {{ rt<T>(x) }}
fn main() -> Int {{ g<D>({MK}) }}""")
    add(f"h4-two-bounded-{g}-S", "a generic g<T> bounded by soft calls the bounded rt<T>; main calls g<D>",
        f"""{items}
{SOFT}
fn rt<U>(s: U) -> Int within soft {{ destroy s; 1 }}
fn g<T>(x: T) -> Int within soft {{ rt<T>(x) }}
fn main() -> Int {{ g<D>({MK}) }}""")
    add(f"h4-callback-{g}-S", "a bounded generic rt<U> hands its U to its callback, whose closure (in main) destroys it",
        f"""{items}
{SOFT}
fn rt<U>(s: U, f: fn(U) -> Unit) -> Int within soft {{ f(s); 1 }}
fn main() -> Int {{ rt<D>({MK}, |y: D| -> Unit {{ destroy y }}) }}""")
    add(f"h4-callback-generic-{g}-S", "a generic g<T> passes the bounded rt<T> a closure destroying its T; main calls g<D>",
        f"""{items}
{SOFT}
fn rt<U>(s: U, f: fn(U) -> Unit) -> Int within soft {{ f(s); 1 }}
fn g<T>(x: T) -> Int {{ rt<T>(x, |y: T| -> Unit {{ destroy y }}) }}
fn main() -> Int {{ g<D>({MK}) }}""")
    add(f"h4-within-{g}-S", "a generic g<T> destroys its T in `within soft`; main calls g<D>",
        f"""{items}
{SOFT}
fn g<T>(x: T) -> Int {{ within soft {{ destroy x }}; 1 }}
fn main() -> Int {{ g<D>({MK}) }}""")
    add(f"h4-within-callee-{g}-S", "a generic g<T> calls kill<T> in `within soft`; main calls g<D>",
        f"""{items}
{SOFT}
fn kill<V>(x: V) -> Unit {{ destroy x }}
fn g<T>(x: T) -> Int {{ within soft {{ kill<T>(x) }}; 1 }}
fn main() -> Int {{ g<D>({MK}) }}""")
    add(f"h4-within-bounded-{g}-S", "a generic g<T> bounded by soft destroys its T in `within soft`; main calls g<D>",
        f"""{items}
{SOFT}
fn g<T>(x: T) -> Int within soft {{ within soft {{ destroy x }}; 1 }}
fn main() -> Int {{ g<D>({MK}) }}""")
    add(f"h4-within-concrete-{g}-S", "main destroys a D in `within soft` (the in-view control)",
        f"""{items}
{SOFT}
fn main() -> Int {{ let d = {MK}; within soft {{ destroy d }}; 1 }}""")
    add(f"h4-clause-within-{g}-S", "a generic handler H<T>'s clause destroys its argument T in `within soft`",
        f"""{items}
{SOFT}
effect Eat<T> {{ tail op eat(x: T) -> Unit; }}
handler H<T> for Eat<T> {{ tail eat(x: T) {{ within soft {{ destroy x }} }} }}
fn main() -> Int {{ with h = H<D> {{ h.eat({MK}) }}; 1 }}""")

# The abstract routes again under a bound admitting no `Free` (`tight`), where no owner a type
# parameter may hold is charged out of view (`admits_owner_use`), so only the glue is held.
TIGHT = "limit tight = names only {} ground {heap, block};"
for g, items in GLUE.items():
    add(f"h4-two-unbounded-{g}-T", "an unbounded generic g<T> calls rt<T> bounded by tight; main calls g<D>",
        f"""{items}
{TIGHT}
fn rt<U>(s: U) -> Int within tight {{ destroy s; 1 }}
fn g<T>(x: T) -> Int {{ rt<T>(x) }}
fn main() -> Int {{ g<D>({MK}) }}""")
    add(f"h4-two-bounded-{g}-T", "a generic g<T> bounded by tight calls rt<T> bounded by tight; main calls g<D>",
        f"""{items}
{TIGHT}
fn rt<U>(s: U) -> Int within tight {{ destroy s; 1 }}
fn g<T>(x: T) -> Int within tight {{ rt<T>(x) }}
fn main() -> Int {{ g<D>({MK}) }}""")
    add(f"h4-within-{g}-T", "a generic g<T> destroys its T in `within tight`; main calls g<D>",
        f"""{items}
{TIGHT}
fn g<T>(x: T) -> Int {{ within tight {{ destroy x }}; 1 }}
fn main() -> Int {{ g<D>({MK}) }}""")
    add(f"h4-within-callee-{g}-T", "a generic g<T> calls kill<T> in `within tight`; main calls g<D>",
        f"""{items}
{TIGHT}
fn kill<V>(x: V) -> Unit {{ destroy x }}
fn g<T>(x: T) -> Int {{ within tight {{ kill<T>(x) }}; 1 }}
fn main() -> Int {{ g<D>({MK}) }}""")
    add(f"h4-clause-within-{g}-T", "a generic handler H<T>'s clause destroys its argument T in `within tight`",
        f"""{items}
{TIGHT}
effect Eat<T> {{ tail op eat(x: T) -> Unit; }}
handler H<T> for Eat<T> {{ tail eat(x: T) {{ within tight {{ destroy x }} }} }}
fn main() -> Int {{ with h = H<D> {{ h.eat({MK}) }}; 1 }}""")
    add(f"h4-callback-generic-{g}-T", "a generic g<T> passes rt<T> (bounded by tight) a closure destroying its T; main calls g<D>",
        f"""{items}
{TIGHT}
fn rt<U>(s: U, f: fn(U) -> Unit) -> Int within tight {{ f(s); 1 }}
fn g<T>(x: T) -> Int {{ rt<T>(x, |y: T| -> Unit {{ destroy y }}) }}
fn main() -> Int {{ g<D>({MK}) }}""")
    add(f"h4-closure-within-{g}-T", "a generic g<T> calls, in `within tight`, a let-bound closure destroying a T it owns",
        f"""{items}
{TIGHT}
fn g<T>(x: T) -> Int {{ let o = Some<T>(x); let c = || -> Unit {{ take_drop<T>(&mut o) }}; within tight {{ c() }}; destroy c; destroy o; 1 }}
fn take_drop<T>(o: &mut Option<T>) -> Unit {{ let v = replace<Option<T>>(o, None<T>); destroy v }}
fn main() -> Int {{ g<D>({MK}) }}""")

# A `dyn` box made in generic code destroying its T, called in a bounded function; a callback
# under an envelope (unbounded callee) destroying a T.
for g, items in GLUE.items():
    add(f"h4-dyn-{g}-T", "a generic g<T> boxes a `dyn` closure destroying an Option<T>; main calls g<D> and hands the box to rt bounded by tight",
        f"""{items}
limit tight = names only {{}} ground {{heap, block, diverge}};
fn rt(f: &Box[_] dyn fn(Option<D>) -> Unit, o: Option<D>) -> Int within tight {{ f(o); 1 }}
fn g<T: portable owned>[al: Alloc]() -> Box[_] dyn fn(Option<T>) -> Unit {{ dyn[al] |x: Option<T>| -> Unit {{ destroy x }} }}
fn main[al: Alloc]() -> Int {{ let f = g<D>[al](); let n = rt(&f, Some<D>({MK})); destroy f; n }}""")
    add(f"h4-envelope-{g}-T", "a generic g<T> passes run<T> (unbounded, callback envelope tight) a closure destroying its T; main calls g<D>",
        f"""{items}
fn run<U>(s: U, f: fn(U) -> Unit within names only {{}} ground {{heap, block}}) -> Int {{ f(s); 1 }}
fn g<T>(x: T) -> Int {{ run<T>(x, |y: T| -> Unit {{ destroy y }}) }}
fn main() -> Int {{ g<D>({MK}) }}""")
