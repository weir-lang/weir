#!/usr/bin/env python3
"""Feeds recorded sessions to two language servers and compares their answers by method.

    scripts/lsp_replay.py [--show METHOD] [--names] [--kept DIR] [--jobs N] [--known FILE [--note | --bless]]
                          <session.json>.. -- <server A> -- <server B>

A session (tests/lsp-sessions/*.json, made by scripts/lsp_record.py) is what a client said, `{"steps":
[..]}`. In it `$REPO` is this repository and `$DIR` a fresh directory. A document opened with the text
`$STD/task.weir` is opened with what that file of std says: a copy of it in the session would be
judged against the interface that std commits today. A step is one of

    {"files": {path: text}}   the client wrote these files, or removed one (null)
    {"send": message}         a request or a notification, as the client wrote it
    {"raw": text}             bytes that are no message, as Latin-1
    {"await": id}             the client waited for the answer to request `id`
    {"publish": [uri, version]}   ... for the diagnostics of a document at a version (null: any)

or one that only the gate plays (selfhost/gate/lsp.weir), as it alone reads what a step `is` to be
answered: here the two servers are held to each other.

`--kept DIR` keeps B's answers in DIR and plays only the sessions it has none of: for an oracle that
does not change. `--jobs N` plays N sessions at once.

Each answer of A is matched with B's to the same request, and the last diagnostics of each document
with B's. What is compared is what a client would do with it: the text after an edit, not the edits;
a list without its order where the protocol gives it none. The exit code is 1 when some differ; with
`--known FILE`, a line `<session> <method>` for each that may, when others do or one of those agrees,
each on a line `DRIFT`. A line that ends in ` ?` is one that differs in some runs, by when the answers
come: it may agree. `--note` only says of a
listed one that it agrees. `--bless` rewrites the others.
"""

import argparse
import collections
import concurrent.futures
import json
import pathlib
import shutil
import subprocess
import sys
import tempfile
import threading
import queue
import re

LIMIT = 20.0
REPO = str(pathlib.Path(__file__).resolve().parent.parent)


class Server:
    def __init__(self, argv, cwd):
        self.child = subprocess.Popen(argv, cwd=cwd, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                      stderr=subprocess.DEVNULL)
        self.inbox = queue.Queue()
        self.answers, self.shown = {}, {}
        threading.Thread(target=self.read, daemon=True).start()

    def read(self):
        out = self.child.stdout
        while True:
            length = None
            while (line := out.readline().strip()):
                name, _, value = line.partition(b":")
                if name.lower() == b"content-length":
                    length = int(value)
            if length is None:
                return self.inbox.put(None)
            self.inbox.put(json.loads(out.read(length)))

    def send(self, message):
        body = json.dumps(message, ensure_ascii=False).encode()
        self.write(b"Content-Length: %d\r\n\r\n%s" % (len(body), body))

    def write(self, data):
        try:
            self.child.stdin.write(data)
            self.child.stdin.flush()
        except BrokenPipeError:
            pass

    def until(self, done):
        """Takes messages until `done()`; whether it came true in time."""
        while not done():
            try:
                m = self.inbox.get(timeout=LIMIT)
            except queue.Empty:
                return False
            if m is None:
                return False
            if m.get("method") == "textDocument/publishDiagnostics":
                p = m["params"]
                self.shown[p["uri"]] = p
            elif "method" not in m:
                self.answers[json.dumps(m.get("id"))] = m
        return True

    def end(self):
        try:
            self.child.stdin.close()
        except BrokenPipeError:
            pass
        self.until(lambda: False)
        try:
            return self.child.wait(LIMIT)
        except subprocess.TimeoutExpired:
            self.child.kill()
            return "killed"


def write_files(files):
    for path, text in files.items():
        f = pathlib.Path(path)
        if text is None:
            f.unlink(missing_ok=True)
        else:
            f.parent.mkdir(parents=True, exist_ok=True)
            f.write_text(text)


def play(argv, session, cwd):
    # The directory of each document was there when the session was recorded, empty where the client
    # had not saved it.
    for uri in re.findall(rf'"file://({re.escape(cwd)}/[^"]*)"', json.dumps(session)):
        pathlib.Path(uri).parent.mkdir(parents=True, exist_ok=True)
    server = Server(argv, cwd)
    late, texts = [], {}

    def settle():
        """Waits for the diagnostics of each open document's last text: a server that is told to
        end before them may show them or not."""
        for uri, version in texts.items():
            if not server.until(lambda: server.shown.get(uri, {}).get("version") == version):
                late.append(uri)
        texts.clear()

    for step in session["steps"]:
        if "send" in step:
            m = step["send"]
            document = (m.get("params") or {}).get("textDocument") or {}
            if m.get("method") in ("textDocument/didOpen", "textDocument/didChange"):
                texts[document["uri"]] = document.get("version")
            elif m.get("method") == "textDocument/didClose":
                texts.pop(document["uri"], None)
            elif m.get("method") in ("shutdown", "exit"):
                settle()
            server.send(m)
        elif "raw" in step:
            server.write(step["raw"].encode("latin1"))
        elif "files" in step:
            write_files(step["files"])
        elif "await" in step:
            key = json.dumps(step["await"])
            if not server.until(lambda: key in server.answers):
                late.append(key)
        elif "publish" in step:
            uri, version = step["publish"]
            if step.get("is") == "nothing":
                # No diagnostics are to come: a wait for them lasts `LIMIT`. What comes is read by the end.
                texts.pop(uri, None)
                continue
            seen = lambda: uri in server.shown and version in (None, server.shown[uri].get("version"))
            if not server.until(seen):
                late.append(uri)
    settle()
    code = server.end()
    return server.answers, server.shown, code, late


def in_dir(value, to):
    if isinstance(value, str):
        return value.replace("$DIR", to).replace("$REPO", REPO).replace("$STD", REPO + "/std")
    if isinstance(value, list):
        return [in_dir(v, to) for v in value]
    if isinstance(value, dict):
        return {in_dir(k, to): in_dir(v, to) for k, v in value.items()}
    return value


def with_std(session):
    """`session`, each document opened as a file of std with that file's text."""
    for step in session["steps"]:
        m = step.get("send") or {}
        if m.get("method") == "textDocument/didOpen":
            d = m["params"]["textDocument"]
            if d["text"].startswith(REPO + "/std/") and "\n" not in d["text"]:
                d["text"] = pathlib.Path(d["text"]).read_text()
    return session


def offset(lines, at):
    """The character of `lines` (with their ends) that the position `at` names."""
    line, units = at["line"], at["character"]
    if line >= len(lines):
        return sum(map(len, lines))
    before = sum(map(len, lines[:line]))
    for i, c in enumerate(lines[line].rstrip("\n")):
        if units <= 0:
            return before + i
        units -= 2 if ord(c) > 0xFFFF else 1
    return before + len(lines[line].rstrip("\n"))


def edited(text, edits):
    *whole, last = text.split("\n")
    lines = [l + "\n" for l in whole] + [last]
    spans = [(offset(lines, e["range"]["start"]), offset(lines, e["range"]["end"]), e["newText"])
             for e in edits]
    for lo, hi, new in sorted(spans, reverse=True):
        text = text[:lo] + new + text[hi:]
    return text


def frozen(value):
    return json.dumps(value, sort_keys=True, ensure_ascii=False)


def one_std(value):
    """`value` with one name for std's files, which each server has where it likes."""
    text = re.sub(r"file://[^\"]*?/weir/std-[0-9a-f]+/", "file://$STD/", json.dumps(value))
    return json.loads(text.replace(f"file://{REPO}/std/", "file://$STD/"))


# What only the self-hosted server offers: an action; the words that its parser reads, which the Rust
# one lists by hand; a type that has a name without a `use`.
OWN_KINDS = {"source.organizeImports"}
KEYWORD = 14
OWN_NAMES = {"Atomic"}


def meaning(method, answer, texts, params):
    """What a client makes of an answer, comparable by `==`."""
    if "error" in answer:
        return ("error", answer["error"].get("code"))
    r = one_std(answer.get("result"))
    if method == "textDocument/formatting":
        return edited(texts.get(params["textDocument"]["uri"], ""), r or [])
    if method == "textDocument/references":
        return sorted(map(frozen, r or []))
    if method == "textDocument/documentHighlight":
        return sorted(frozen(h["range"]) for h in r or [])
    if method == "textDocument/codeAction":
        return [a for a in r or [] if a.get("kind") not in OWN_KINDS]
    if method == "textDocument/completion":
        items = r["items"] if isinstance(r, dict) else r or []
        return sorted((i["label"], i.get("kind")) for i in items
                      if i.get("kind") != KEYWORD and i["label"] not in OWN_NAMES)
    if method == "initialize":
        return sorted(k for k in (r or {}).get("capabilities", {}) if k not in ("foldingRangeProvider",))
    return r


def documents(session):
    """The text of each document when each request was sent, by the request's id."""
    now, at = {}, {}
    for step in session["steps"]:
        m = step.get("send") or {}
        p, method = m.get("params") or {}, m.get("method")
        if method == "textDocument/didOpen":
            now[p["textDocument"]["uri"]] = p["textDocument"]["text"]
        elif method == "textDocument/didChange":
            uri = p["textDocument"]["uri"]
            for c in p["contentChanges"]:
                now[uri] = edited(now[uri], [{"range": c["range"], "newText": c["text"]}]) \
                    if "range" in c else c["text"]
        elif "id" in m:
            at[json.dumps(m["id"])] = dict(now)
    return at


def main():
    argv = sys.argv[1:]
    if argv.count("--") != 2:
        sys.exit(__doc__)
    first = argv.index("--")
    second = argv.index("--", first + 1)
    servers = [argv[first + 1:second], argv[second + 1:]]
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--show", help="print the answers of this method that differ")
    ap.add_argument("--names", action="store_true", help="name the sessions some answer differs in")
    ap.add_argument("--kept", help="where B's answers are kept")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--known", help="what is known to differ")
    ap.add_argument("--note", action="store_true", help="a listed one that agrees is no failure")
    ap.add_argument("--bless", action="store_true", help="rewrite it")
    ap.add_argument("sessions", nargs="+")
    o = ap.parse_args(argv[:first])
    same, total = collections.Counter(), collections.Counter()
    differ = collections.defaultdict(list)

    def both(path):
        raw = json.loads(pathlib.Path(path).read_text())
        # One place for both, so that their answers name the same files.
        d = tempfile.mkdtemp()
        session = with_std(in_dir(raw, d))
        kept = pathlib.Path(o.kept, pathlib.Path(path).name) if o.kept else None
        played = []
        for s in servers:
            if s is servers[1] and kept and kept.exists():
                played.append(json.loads(kept.read_text().replace("$DIR", d)))
                continue
            pathlib.Path(d).mkdir(exist_ok=True)
            played.append(play(s, session, d))
            shutil.rmtree(d)
            if s is servers[1] and kept:
                kept.parent.mkdir(parents=True, exist_ok=True)
                kept.write_text(json.dumps(played[1]).replace(d, "$DIR"))
        return path, session, played

    with concurrent.futures.ThreadPoolExecutor(o.jobs) as pool:
        results = list(pool.map(both, o.sessions))
    for path, session, ((a, shown_a, code_a, _), (b, shown_b, code_b, _)) in results:
        texts = documents(session)
        rows = []
        for step in session["steps"]:
            m = step.get("send") or {}
            if "id" not in m or "method" not in m:
                continue
            key, method = json.dumps(m["id"]), m["method"]
            said = [meaning(method, x[key], texts[key], m.get("params")) if key in x else "no answer"
                    for x in (a, b)]
            why = [x.get(key, {}).get("error", {}).get("message", "") for x in (a, b)]
            rows.append((method, m.get("params"), said, why))
        for uri in shown_a.keys() | shown_b.keys():
            said = [sorted((frozen(x["range"]), x["severity"], x["code"]) for x in
                           s.get(uri, {"diagnostics": []})["diagnostics"]) for s in (shown_a, shown_b)]
            rows.append(("publishDiagnostics", uri, said, ("", "")))
        rows.append(("exit code", None, [code_a, code_b], ("", "")))
        for method, params, (x, y), why in rows:
            total[method] += 1
            if x == y:
                same[method] += 1
            else:
                differ[method].append((path, params, x, y, *why))
    for method in sorted(total):
        print(f"{method:34} {same[method]:4} of {total[method]:4}")
    for path, params, x, y, u, v in differ.get(o.show, []) + differ.get("textDocument/" + (o.show or ""), []):
        print(f"\n{path} {frozen(params)}\n  A {frozen(x)[:2000]} {u}\n  B {frozen(y)[:2000]} {v}")
    if o.names:
        for path in sorted({p for rows in differ.values() for p, *_ in rows}):
            print(path)
    if o.known:
        got = {f"{pathlib.Path(p).stem} {method}" for method, rows in differ.items() for p, *_ in rows}
        with open(o.known) as f:
            text = f.read().splitlines()
        head = [l for l in text if l.startswith("#")]
        lines = {l for l in text if l and not l.startswith("#")}
        may = {l.removesuffix(" ?") for l in lines if l.endswith(" ?")}
        known = {l for l in lines if not l.endswith(" ?")}
        got -= may
        if o.bless:
            kept = {l + " ?" for l in may}
            pathlib.Path(o.known).write_text("\n".join(head + sorted(got | kept)) + "\n")
            return
        for l in sorted(got - known):
            print(f"DRIFT {l}: the two differ")
        for l in sorted(known - got):
            print(f"{'note:' if o.note else 'DRIFT'} {l}: it no longer differs: take it out of {o.known}")
        sys.exit(1 if got - known or known - got and not o.note else 0)
    sys.exit(1 if any(differ.values()) else 0)


if __name__ == "__main__":
    main()
