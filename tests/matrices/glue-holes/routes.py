#!/usr/bin/env python3
"""Glue holes (round r6700, the RetireAttempt hunt's owner and type-parameter routes), one module each.
h3.py (prefix h3-own-, decision 6842): a `terminal` clause running the backing of an owner whose clause loops.
h4.py (prefix h4-, decision 6841): a bounded extent destroying values of a type parameter whose instance's glue
runs inside the bound. Each module's docstring gives its axes; each probe: `// route: …` then Core W.

Subject rules: R-BoundSupply R-Conform R-Dyn R-Escape R-Residual R-Spawn

usage: routes.py --emit DIR (writes DIR/glue-holes-<row>.w); `just matrices glue-holes` checks every program and
runs the monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt). Results history:
spikes/retire-kernel/holes/.
"""
import os, sys

sys.dont_write_bytecode = True  # write nowhere but DIR
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import h3, h4  # noqa: E402


def programs():
    out = {}
    for mod in (h4, h3):
        for name, (route, src) in sorted(mod.probes.items()):
            out[name + ".w"] = f"// route: {route}\n{src}"
    return out


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for row, src in programs().items():
        with open(os.path.join(sys.argv[2], "glue-holes-" + row), "w") as f:
            f.write(src)


if __name__ == "__main__":
    main()
