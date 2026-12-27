"""The counts the public pages state, and the links they hold; scripts/guarantees.py runs both.

A count a page states that the public tree can compute is written between markers, which
Markdown and HTML both render as nothing:

    <!-- n:accept -->2,558<!-- /n -->

`guarantees.py --write` rewrites every marked value from the tree, and `guarantees.py --check` (in
`just quick`, CI and `just harness lint`) fails, naming the line, on a stale value or an unknown key.
The keys (`values`):

  rules             rules stated in docs/core.md §1–§4 (scripts/metrics.py's count); `rules-r` and
                    `rules-w` are those named `R-` and `W-`, `rules-large` those past its size
                    trigger, `rule-words` their words to the nearest thousand
  accept, reject    corpus cases, tests/corpus/{accept,reject}/*.w; `corpus` is their sum
  model-diff-cases  corpus cases model/inside.txt lists, which `just model-diff` holds to weir check
  std-modules       std/*.weir; `std-module-list` is their names, each in backticks, joined by `, `

A count only the maintainers' records can give (hole fixes, decisions) is never marked: a public
page carries no number that only a private file can check (CONTRIBUTING.md invariant 3). A page
saying "no `sorry`" fails the check while model/KW holds one.

Every relative link of the Markdown pages in LINKED (`[text](path)`, `src=`, `srcset=`) must name a
file of the public tree, through no symbolic link (the maintainers' records are links into a private
repository, absent from a public clone), and its `#anchor`, into a Markdown file, a heading there.
"""
import re
from pathlib import Path, PurePosixPath

import metrics

# Pages whose marked counts are checked and rewritten.
NUMBERED = ["README.md", "CHANGELOG.md", "docs/design.md", "docs/roadmap.md", "playground/landing/index.html"]
# Pages whose relative links are checked.
LINKED = ["README.md", "CHANGELOG.md", "CONTRIBUTING.md", "SECURITY.md", "docs/roadmap.md"]
# Pages whose "no `sorry`" is checked against model/KW.
NO_SORRY = ["README.md", "model/README.md"]
MARKER = re.compile(r"<!-- n:([a-z-]+) -->(.*?)<!-- /n -->")
FENCE = re.compile(r"^(```|~~~).*?^\1[ \t]*$", re.M | re.S)
CODE_SPAN = re.compile(r"(`+)(?:(?!\1).)+?\1", re.S)
LINK = re.compile(r"\]\(\s*<?([^)\s>]+)>?(?:\s+\"[^\"]*\")?\s*\)|\b(?:src|srcset)=\"([^\"]+)\"")
SCHEME = re.compile(r"^[a-z][a-z0-9+.-]*:", re.I)
HEADING = re.compile(r"^(#{1,6})\s+(.*?)\s*#*\s*$")
SORRY = re.compile(r"\bsorry\b")


def values(root):
    """{key: text} of every count a marker may name, computed from the tree at `root`."""
    root = Path(root)
    core = (root / "docs/core.md").read_text()
    accept = len(list((root / "tests/corpus/accept").glob("*.w")))
    reject = len(list((root / "tests/corpus/reject").glob("*.w")))
    inside = {l.strip() for l in (root / "model/inside.txt").read_text().splitlines() if l.strip()}
    mods = sorted(p.stem for p in (root / "std").glob("*.weir"))
    lines = metrics.spec_sections(core)
    rules = metrics.rules(lines)
    counts = {
        "rules": len(rules),
        "rules-r": sum(r.startswith("R-") for r in rules),
        "rules-w": sum(r.startswith("W-") for r in rules),
        "rules-large": sum(e > metrics.SIZE_CEILING for e in metrics.clause_eqs(core).values()),
        "rule-words": round(sum(map(sum, metrics.rule_words(lines).values())), -3),
        "accept": accept,
        "reject": reject,
        "corpus": accept + reject,
        "model-diff-cases": sum((root / "tests/corpus" / c).is_file() for c in inside),
        "std-modules": len(mods),
    }
    out = {k: f"{v:,}" for k, v in counts.items()}
    out["std-module-list"] = ", ".join(f"`{m}`" for m in mods)
    return out


def sorries(root):
    """`sorry`s under model/KW, counted as scripts/metrics.py's `sorry` column counts them."""
    return sum(len(SORRY.findall(p.read_text())) for p in (Path(root) / "model/KW").rglob("*.lean"))


def rewrite(text, vals):
    """`text` with every marker's value replaced by the tree's; unknown keys are left as they are."""
    return MARKER.sub(lambda m: f"<!-- n:{m.group(1)} -->{vals.get(m.group(1), m.group(2))}<!-- /n -->", text)


def number_findings(rel, text, vals):
    out = []
    for n, line in enumerate(text.splitlines(), 1):
        for m in MARKER.finditer(line):
            key, have = m.group(1), m.group(2)
            if key not in vals:
                out.append(f"{rel}:{n}: marker `n:{key}` names no count scripts/pages.py computes ({', '.join(vals)})")
            elif have != vals[key]:
                out.append(f"{rel}:{n}: `{key}` is `{have}`, the tree gives `{vals[key]}`; "
                           "run python3 scripts/guarantees.py --write")
    return out


def slug(heading):
    """GitHub's anchor for a heading: links and code marks dropped, lower case, punctuation other
    than `-` and `_` removed, each space a `-`."""
    text = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", heading)
    text = re.sub(r"<[^>]+>", "", text).replace("`", "").replace("*", "").lower()
    return re.sub(r"[^\w\- ]", "", text).replace(" ", "-")


def anchors(text):
    """The anchors of a Markdown text's headings, a repeated one numbered as GitHub numbers it."""
    seen, out = {}, set()
    for line in FENCE.sub("", text).splitlines():
        m = HEADING.match(line)
        if m:
            s = slug(m.group(2))
            out.add(f"{s}-{seen[s]}" if s in seen else s)
            seen[s] = seen.get(s, 0) + 1
    return out


def link_targets(text):
    """[(line, target)] of a Markdown text's links, outside code blocks and code spans."""
    blanked = FENCE.sub(lambda m: "\n" * m.group(0).count("\n"), text)
    blanked = CODE_SPAN.sub(lambda m: re.sub(r"[^\n]", " ", m.group(0)), blanked)
    out = []
    for n, line in enumerate(blanked.splitlines(), 1):
        for m in LINK.finditer(line):
            if m.group(1):
                out.append((n, m.group(1)))
            else:
                out += [(n, part.split()[0]) for part in m.group(2).split(",") if part.strip()]
    return out


def resolve(rel, path):
    """The repository path `path`, written in page `rel`, names; None when it leaves the repository."""
    parts = []
    for p in (PurePosixPath(rel).parent / path).parts:
        if p == "..":
            if not parts:
                return None
            parts.pop()
        elif p != ".":
            parts.append(p)
    return "/".join(parts)


def link_findings(root, rel, text, read):
    out = []
    for n, target in link_targets(text):
        if SCHEME.match(target):
            continue
        path, _, frag = target.partition("#")
        path = path.split("?", 1)[0]
        name = resolve(rel, path) if path else rel
        if name is None or path.startswith("/"):
            out.append(f"{rel}:{n}: link `{target}` leaves the repository")
            continue
        cur = Path(root)
        for part in PurePosixPath(name).parts:
            cur = cur / part
            if cur.is_symlink():
                out.append(f"{rel}:{n}: link `{target}` passes through `{cur.relative_to(root)}`, a link into the "
                           "maintainers' private repository, which a public clone lacks (CONTRIBUTING.md invariant 3)")
                break
        else:
            if not cur.exists():
                out.append(f"{rel}:{n}: link `{target}` names `{name}`, which does not exist")
            elif frag and cur.is_file() and cur.suffix == ".md" and frag not in anchors(read(name)):
                out.append(f"{rel}:{n}: link `{target}`: `{name}` has no heading whose anchor is `#{frag}`")
    return out


def findings(root, texts=None, vals=None):
    """Every stale or unknown marker, broken link and false "no `sorry`"; `texts` ({page: text})
    stands in for files and `vals` for the tree's counts (scripts/guarantees_test.sh plants faults
    through them)."""
    root = Path(root)
    texts = texts or {}

    def read(rel):
        return texts[rel] if rel in texts else (root / rel).read_text()

    def present(rel):
        return rel in texts or (root / rel).exists()

    vals = values(root) if vals is None else vals
    out = []
    for rel in NUMBERED:
        if present(rel):
            out += number_findings(rel, read(rel), vals)
    for rel in LINKED:
        if present(rel):
            out += link_findings(root, rel, read(rel), read)
    claims = [rel for rel in NO_SORRY if present(rel) and "no `sorry`" in read(rel)]
    if claims and (count := sorries(root)):
        out += [f"{rel}: says no `sorry`, but model/KW holds {count}" for rel in claims]
    return out


def write(root):
    """Rewrite every marked count of the NUMBERED pages from the tree."""
    root = Path(root)
    vals = values(root)
    for rel in NUMBERED:
        path = root / rel
        if path.exists():
            text = path.read_text()
            if (new := rewrite(text, vals)) != text:
                path.write_text(new)
