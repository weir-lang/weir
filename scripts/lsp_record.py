#!/usr/bin/env python3
"""Turns logs of what a client and `weir lsp` said into sessions for scripts/lsp_replay.py.

    scripts/lsp_record.py <repository> <scratch directory> <out directory> <log.jsonl>..

A log is a line an event, `[kind, value]` in their order: `client` and `server` a message, `raw` bytes
of the client's that are no message, `files` the texts that changed on disk before the next message
(null: gone), `eof` the client's end of input, `exit` the server's code. The client is taken to have
waited for each answer and each publication that came before it spoke again. A path of the
repository is written `$REPO`, one of the scratch directory or of /tmp `$DIR`.
"""

import json
import pathlib
import re
import sys


def steps(events):
    waits = []
    for kind, v in events:
        if kind == "server":
            if v.get("method") == "textDocument/publishDiagnostics":
                waits.append({"publish": [v["params"]["uri"], v["params"].get("version")]})
            elif "method" not in v and v.get("id") is not None:
                waits.append({"await": v["id"]})
            continue
        if kind == "exit":
            break
        yield from waits
        waits = []
        if kind == "client":
            yield {"send": v}
        elif kind == "raw":
            yield {"raw": v}
        elif kind == "files":
            # The server's own copy of std is not the client's to write.
            v = {path: text for path, text in v.items() if "/weir/std" not in path}
            if v:
                yield {"files": v}
    yield from waits


def main():
    repo, scratch, out, *logs = sys.argv[1:]
    pathlib.Path(out).mkdir(parents=True, exist_ok=True)
    for path in logs:
        text = pathlib.Path(path).read_text()
        # Each run has scratch directories of its own: they are numbered as they come.
        made = {}
        text = re.sub(re.escape(scratch.rstrip("/")) + r"/([\w.-]+)",
                      lambda m: "$DIR/" + made.setdefault(m[1], f"d{len(made)}"), text)
        text = text.replace(repo.rstrip("/"), "$REPO").replace("file:///tmp/", "file://$DIR/tmp/")
        events = [json.loads(line) for line in text.splitlines()]
        if not any(k == "client" for k, _ in events):
            continue
        name = pathlib.Path(path).name.replace(".0.jsonl", "").replace(".jsonl", "")
        # A line a step, so that a diff shows which changed.
        lines = ",\n".join(json.dumps(s, ensure_ascii=False) for s in steps(events))
        pathlib.Path(out, name + ".json").write_text('{"steps": [\n' + lines + "\n]}\n")


if __name__ == "__main__":
    main()
