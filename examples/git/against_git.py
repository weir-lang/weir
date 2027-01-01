#!/usr/bin/env python3
"""Runs wgit (examples/git) beside the system's git and compares what they say and leave behind.

    weir build -O examples/git/main.weir -o /tmp/wgit
    examples/git/against_git.py /tmp/wgit [REPOSITORY]

Everything is made beneath $TMPDIR and removed after. With a REPOSITORY, a clone of it is read as
well: its history, a hundred of its commits as patches, and the checkout of three of them.
"""
import hashlib, os, random, shutil, subprocess, sys, tempfile, zlib

WGIT = os.path.abspath(sys.argv[1])
ENV = {
    "PATH": os.environ["PATH"], "HOME": "/nonexistent", "TMPDIR": os.environ.get("TMPDIR", "/tmp"),
    "GIT_CONFIG_NOSYSTEM": "1", "LC_ALL": "C", "TZ": "UTC",
    "GIT_AUTHOR_NAME": "A U Thor", "GIT_AUTHOR_EMAIL": "author@example.com",
    "GIT_COMMITTER_NAME": "C O Mitter", "GIT_COMMITTER_EMAIL": "committer@example.com",
}
CLOCK = [1112911993]
checks = 0


def run(argv, cwd, ok=True, stdin=None):
    env = dict(ENV, GIT_AUTHOR_DATE=f"{CLOCK[0]} -0700", GIT_COMMITTER_DATE=f"{CLOCK[0]} -0700")
    p = subprocess.run(argv, cwd=cwd, env=env, input=stdin, capture_output=True)
    if ok and p.returncode != 0:
        sys.exit(f"{argv} in {cwd}: exit {p.returncode}\n{p.stderr.decode(errors='replace')}")
    return p


def git(cwd, *args, **k):
    fixed = ["-c", "core.abbrev=7", "-c", "advice.statusHints=false", "-c", "diff.renames=false",
             "-c", "status.renames=false", "-c", "init.defaultBranch=main", "-c", "log.mailmap=false"]
    return run(["git", *fixed, *args], cwd, **k).stdout


def wgit(cwd, *args, **k):
    return run([WGIT, *args], cwd, **k).stdout


def same(what, a, b):
    global checks
    checks += 1
    if a != b:
        for name, text in (("wgit", a), ("git", b)):
            with open(os.path.join(TOP, "differs-" + name), "wb") as f:
                f.write(text if isinstance(text, bytes) else repr(text).encode())
        sys.exit(f"{what}: they differ; see {TOP}/differs-wgit and differs-git")


def write(root, path, data, mode=0o644):
    full = os.path.join(root, path)
    os.makedirs(os.path.dirname(full), exist_ok=True)
    if os.path.lexists(full):
        os.remove(full)
    with open(full, "wb") as f:
        f.write(data)
    os.chmod(full, mode)


def files(root):
    """Each file beneath `root` but `.git`, with its kind, its x bit and its bytes."""
    found = {}
    for dir_, dirs, names in os.walk(root):
        if ".git" in dirs:
            dirs.remove(".git")
        for n in names + [d for d in dirs if os.path.islink(os.path.join(dir_, d))]:
            p = os.path.join(dir_, n)
            rel = os.path.relpath(p, root)
            if os.path.islink(p):
                found[rel] = ("link", os.readlink(p))
            else:
                with open(p, "rb") as f:
                    found[rel] = ("file", os.stat(p).st_mode & 0o100, hashlib.sha1(f.read()).hexdigest())
    return found


def agree(repo, what):
    """All that both say of the repository as it is."""
    same(f"{what}: status", wgit(repo, "status"), git(repo, "status"))
    same(f"{what}: status -s", wgit(repo, "status", "-s"), git(repo, "status", "--porcelain"))
    same(f"{what}: diff", wgit(repo, "diff"), git(repo, "diff"))
    if run(["git", "rev-parse", "-q", "--verify", "HEAD"], repo, ok=False).returncode == 0:
        same(f"{what}: diff --cached", wgit(repo, "diff", "--cached"), git(repo, "diff", "--cached"))
        same(f"{what}: diff HEAD", wgit(repo, "diff", "HEAD"), git(repo, "diff", "HEAD"))
        same(f"{what}: log", wgit(repo, "log"), git(repo, "log"))
        same(f"{what}: log --oneline", wgit(repo, "log", "--oneline"), git(repo, "log", "--oneline"))


def objects(repo):
    out = git(repo, "cat-file", "--batch-all-objects", "--batch-check=%(objectname) %(objecttype)")
    return [line.split() for line in out.decode().splitlines()]


def reads_all(repo, most=None):
    """`cat-file` of each object, or `most` of them."""
    every = objects(repo)
    for id_, kind in every if most is None else random.sample(every, min(most, len(every))):
        same(f"cat-file -p {id_}", wgit(repo, "cat-file", "-p", id_), git(repo, "cat-file", "-p", id_))
        same(f"cat-file -t {id_}", wgit(repo, "cat-file", "-t", id_).strip().decode(), kind)


def fsck(repo):
    run(["git", "fsck", "--strict", "--no-dangling"], repo)


def a_repository_of_its_own(top):
    """One made by wgit alone, each step looked at by git."""
    r = os.path.join(top, "own")
    os.mkdir(r)
    wgit(r, "init")
    git(r, "status")
    agree(r, "empty")
    write(r, "a.txt", b"one\ntwo\nthree\n")
    write(r, "dir/run.sh", b"#!/bin/sh\necho hi\n", 0o755)
    write(r, "dir/deep/b.txt", b"")
    write(r, "dir.x", b"beside dir\n")
    write(r, "with space", b"no end of line")
    write(r, "quo\"te\t\xc3\xa9".encode("latin-1").decode("utf-8", "surrogateescape"), b"x\n")
    write(r, "binary", bytes(range(256)) * 9)
    write(r, "ignored.o", b"")
    write(r, "out/all", b"")
    write(r, ".gitignore", b"*.o\nout/\n")
    os.symlink("a.txt", os.path.join(r, "link"))
    agree(r, "untracked")
    wgit(r, "add", ".")
    agree(r, "added")
    fsck(r)
    same("the tree", git(r, "write-tree"), git(r, "write-tree"))
    same("commit", wgit(r, "commit", "-m", "first\n\n\nbody\ttab  \n"),
         b"[main (root-commit) " + git(r, "rev-parse", "HEAD")[:7] + b"] first\n" + summary(r))
    agree(r, "one commit")
    CLOCK[0] += 60
    write(r, "a.txt", b"one\n2\nthree\nfour\n")
    os.remove(os.path.join(r, "dir.x"))
    os.chmod(os.path.join(r, "with space"), 0o755)
    write(r, "link", b"no link now\n")
    write(r, "new/file", b"new\n")
    agree(r, "changed")
    wgit(r, "add", "a.txt", "dir.x", "link")
    agree(r, "half added")
    write(r, "a.txt", b"one\n2\nthree\nfour\nfive\n")
    agree(r, "added and changed again")
    wgit(r, "add", ".")
    same("commit", wgit(r, "commit", "-m", "second"),
         b"[main " + git(r, "rev-parse", "HEAD")[:7] + b"] second\n" + summary(r))
    agree(r, "two commits")
    same("the log of HEAD", git(r, "log", "-g", "--format=%H %gs"),
         git(r, "log", "-g", "--format=%H %gs", "main"))
    # To and fro between the two, and a branch.
    was = files(r)
    said = wgit(r, "checkout", "HEAD~1")
    same("checkout", said, b"HEAD is now at " + git(r, "rev-parse", "HEAD")[:7] + b"\n")
    agree(r, "detached")
    wgit(r, "checkout", "main")
    same("the files of main", files(r), was)
    agree(r, "back")
    wgit(r, "checkout", "-b", "topic", "main~")
    agree(r, "topic")
    CLOCK[0] += 60
    write(r, "topic.txt", b"topic\n")
    wgit(r, "add", "topic.txt")
    wgit(r, "commit", "-m", "on topic")
    # Work that is in no commit is not overwritten.
    write(r, "a.txt", b"precious\n")
    refused = run([WGIT, "checkout", "main"], r, ok=False)
    same("a checkout refused", (refused.returncode, b"a.txt" in refused.stderr), (1, True))
    with open(os.path.join(r, "a.txt"), "rb") as f:
        same("the work kept", f.read(), b"precious\n")
    wgit(r, "checkout", "-f", "topic")
    agree(r, "forced")
    git(r, "commit", "-q", "--allow-empty", "--allow-empty-message", "-m", "")
    git(r, "merge", "-q", "-m", "merged", "main")
    agree(r, "a merge")
    # A merge that cannot end: both sides changed, both made, one side took it away.
    git(r, "checkout", "-q", "-b", "left")
    write(r, "a.txt", b"left\n")
    write(r, "both", b"left\n")
    os.remove(os.path.join(r, "new/file"))
    git(r, "add", "-A")
    git(r, "commit", "-q", "-m", "left")
    git(r, "checkout", "-q", "-b", "right", "left~")
    write(r, "a.txt", b"right\n")
    write(r, "both", b"right\n")
    write(r, "new/file", b"changed\n")
    git(r, "add", "-A")
    git(r, "commit", "-q", "-m", "right")
    same("a merge stops", git(r, "merge", "left", ok=False)[-19:], b"commit the result.\n")
    same("status -s of it", wgit(r, "status", "-s"), git(r, "status", "--porcelain"))
    same("a commit of it", run([WGIT, "commit", "-m", "x"], r, ok=False).returncode, 1)
    git(r, "merge", "--abort")
    git(r, "checkout", "-q", "topic")
    fsck(r)
    reads_all(r)
    before = objects(r)
    wgit(r, "repack")
    same("no loose object", git(r, "count-objects"), b"0 objects, 0 kilobytes\n")
    same("the objects", objects(r), before)
    fsck(r)
    git(r, "verify-pack", *[os.path.join(".git/objects/pack", n) for n in os.listdir(os.path.join(r, ".git/objects/pack")) if n.endswith(".idx")])
    reads_all(r)
    agree(r, "packed")
    fresh = os.path.join(top, "fresh")
    git(top, "clone", "-q", "--no-local", r, fresh)
    same("a clone", files(fresh), {k: v for k, v in files(r).items() if k not in ("ignored.o", "out/all")})


def summary(r):
    """What `git commit` says of HEAD's files."""
    out = git(r, "show", "--shortstat", "--summary", "--format=", "HEAD")
    return out


def names_of_bytes(top):
    r = os.path.join(top, "own")
    for data in (b"", b"hello\n", bytes(range(256)) * 300, b"a" * 100000):
        same("hash-object", wgit(r, "hash-object", "--stdin", stdin=data), git(r, "hash-object", "--stdin", stdin=data))
    write(top, "f", b"by name\n")
    same("hash-object -w", wgit(r, "hash-object", "-w", "../f"), git(r, "hash-object", "../f"))
    same("it is kept", git(r, "cat-file", "blob", git(r, "hash-object", "../f").decode().strip()), b"by name\n")


def many_texts(top, n):
    """Texts edited at random: the same patch as git's, and one that applies."""
    r = os.path.join(top, "texts")
    os.mkdir(r)
    git(r, "init", "-q")
    rand = random.Random(7)
    pool = ["", "}", "{", "    x = 1;", "    if a {", "        return", "fn f() {", "fn g() {", "\tz", "end", "  }"]
    def text(k):
        return [rand.choice(pool) if rand.random() < .7 else f"line {rand.randrange(k + 1)}" for _ in range(k)]
    olds, news = {}, {}
    for i in range(n):
        old = text(rand.choice([0, 1, 3, 10, 40, 200, 1500]))
        new = list(old)
        for _ in range(rand.choice([1, 2, 5, 60])):
            at, k = rand.randrange(len(new) + 1), rand.randrange(4)
            new[at:at + k] = text(rand.randrange(4))
        if rand.random() < .1:
            new = text(len(old))
        for all_, lines in ((olds, old), (news, new)):
            all_[f"t{i:04}"] = ("\n".join(lines) + ("\n" if lines and rand.random() < .9 else "")).encode()
    for all_ in (olds, news):
        for path, data in all_.items():
            write(r, path, data)
        git(r, "add", "-A")
        git(r, "commit", "-q", "-m", "texts")
    same("random texts", wgit(r, "diff", "HEAD~", "HEAD"), git(r, "diff", "HEAD~", "HEAD"))


def ends_of_texts(top):
    """Blank lines at a text's end, which could go in several places."""
    r = os.path.join(top, "ends")
    os.mkdir(r)
    git(r, "init", "-q")
    pairs = [(b"\n\n", b"\n"), (b"x\n\n\n", b"x\n\n"), (b"x\nx\n", b"x\n"), (b"a\n\n\n", b"a\n\n"),
             (b"a\n\n\nb\n", b"a\n\nb\n"), (b"}\n}\n", b"}\n"), (b"  x\n\n  x\n\n", b"  x\n\n")]
    for a, b in pairs + [(b, a) for a, b in pairs]:
        write(r, "f", a)
        git(r, "add", "f")
        write(r, "f", b)
        same(f"{a} to {b}", wgit(r, "diff"), git(r, "diff"))
    git(r, "commit", "-q", "--cleanup=verbatim", "-m", "\n \n  indented\n  more\n\nbody\n")
    agree(r, "a message that starts with blanks")


def one_place_two_things(top):
    """A path that is a file, a link, a directory or a submodule on either side, with and without
    something else in the way: moved as git moves it, or refused with nothing touched."""
    r = os.path.join(top, "places")
    os.mkdir(r)
    git(r, "init", "-q")
    write(r, "z", b"z\n")
    git(r, "add", "z")
    git(r, "commit", "-q", "-m", "z")
    start = git(r, "rev-parse", "HEAD").decode().strip()
    kinds = {
        "none": lambda: None,
        "file": lambda: write(r, "p", b"file\n"),
        "link": lambda: os.symlink("z", os.path.join(r, "p")),
        "dir": lambda: (write(r, "p/x", b"x\n"), write(r, "p/y/z", b"y\n")),
        "sub": lambda: git(r, "update-index", "--add", "--cacheinfo", f"160000,{start},p"),
    }
    for name, make in kinds.items():
        git(r, "checkout", "-q", "-B", name, start)
        shutil.rmtree(os.path.join(r, "p"), ignore_errors=True)
        make()
        if name not in ("sub", "none"):
            git(r, "add", "p")
        write(r, "z", name.encode() * 3)
        git(r, "add", "z")
        git(r, "commit", "-q", "-m", name)
        git(r, "checkout", "-q", "-f", name)

    # What the user did since: git's answer, and the work kept, are the measure.
    def link_for_dir(c):
        write(c, "mine/x", b"x\n")
        write(c, "mine/y/z", b"y\n")
        if os.path.isdir(os.path.join(c, "p")):
            shutil.rmtree(os.path.join(c, "p"))
        if not os.path.lexists(os.path.join(c, "p")):
            os.symlink("mine", os.path.join(c, "p"))
    since = {
        "nothing": lambda c: None,
        "a file of its own": lambda c: os.path.lexists(os.path.join(c, "p")) or write(c, "p", b"mine\n"),
        "a file inside": lambda c: os.path.isfile(os.path.join(c, "p")) or os.path.islink(os.path.join(c, "p")) or write(c, "p/mine", b"mine\n"),
        "a name alike": lambda c: write(c, "pq/x", b"mine\n"),
        "a link": link_for_dir,
        "staged inside": lambda c: os.path.isfile(os.path.join(c, "p")) or os.path.islink(os.path.join(c, "p")) or (write(c, "p/x/deep", b"mine\n") if not os.path.exists(os.path.join(c, "p/x")) else write(c, "p/n", b"mine\n"), git(c, "add", "-A", ok=False)),
        "out of the index": lambda c: git(c, "rm", "-q", "-r", "--cached", "--ignore-unmatch", "p"),
    }
    for a in kinds:
        for b in kinds:
            for what, change in since.items():
                if a == b:
                    continue
                ends = []
                git(r, "checkout", "-q", "-f", a)
                git(r, "clean", "-q", "-ffdx")
                for tool in (WGIT, "git"):
                    c = os.path.join(top, "copy")
                    shutil.rmtree(c, ignore_errors=True)
                    shutil.copytree(r, c, symlinks=True)
                    change(c)
                    was = files(c), git(c, "status", "--porcelain", ok=False)
                    p = run([tool, "checkout", b], c, ok=False)
                    now = files(c), git(c, "status", "--porcelain", ok=False)
                    if p.returncode != 0:
                        same(f"{a} to {b} with {what}: refused, and nothing touched", now, was)
                    ends.append((p.returncode != 0, now))
                # wgit refuses more: a user moves what is in the way. It never does what git refuses.
                if ends[1][0]:
                    same(f"{a} to {b} with {what}: refused as git does", ends[0][0], True)
                elif not ends[0][0]:
                    same(f"{a} to {b} with {what}", ends[0][1], ends[1][1])
                elif what == "nothing":
                    sys.exit(f"{a} to {b}: refused")


def made_to_harm(top):
    """Repositories that mean harm, or are kept in ways wgit has not: refused, and left as they are."""
    r = os.path.join(top, "harm")
    os.mkdir(r)
    git(r, "init", "-q")
    write(r, "z", b"z\n")
    git(r, "add", "z")
    git(r, "commit", "-q", "-m", "z")

    def refused(what, *args, says):
        was = files(r), git(r, "status", "--porcelain"), sorted(os.listdir(os.path.join(r, ".git/hooks")))
        p = run([WGIT, *args], r, ok=False)
        same(what, (p.returncode, says in p.stderr or p.stderr), (1, True))
        same(what, (files(r), git(r, "status", "--porcelain"), sorted(os.listdir(os.path.join(r, ".git/hooks")))), was)

    def put(kind, data):
        id_ = hashlib.sha1(b"%s %d\0" % (kind, len(data)) + data).hexdigest()
        path = os.path.join(r, ".git/objects", id_[:2], id_[2:])
        if not os.path.exists(path):
            write(r, path, zlib.compress(b"%s %d\0" % (kind, len(data)) + data))
        return id_

    def commit(*entries):
        tree = put(b"tree", b"".join(m + b" " + n + b"\0" + bytes.fromhex(i) for m, n, i in entries))
        return put(b"commit", f"tree {tree}\nauthor A <a> 1 +0000\ncommitter A <a> 1 +0000\n\nx\n".encode())
    script = put(b"blob", b"#!/bin/sh\necho harm\n")
    inside = put(b"tree", b"100755 post-checkout\0" + bytes.fromhex(script))
    hooks = put(b"blob", b".git/hooks")
    refused("a link and a directory of one name", "checkout",
            commit((b"120000", b"a", hooks), (b"40000", b"a", inside)), says=b"a/post-checkout")
    refused("the same, apart", "checkout",
            commit((b"120000", b"a", hooks), (b"100644", b"a.b", script), (b"40000", b"a", inside)), says=b"a/post-checkout")
    refused("one name twice", "checkout",
            commit((b"100644", b"a", hooks), (b"100644", b"a", script)), says=b"twice")
    for name in (b"..", b".git", b".GIT", b"."):
        refused("a file outside", "checkout", commit((b"40000", name, inside)), says=b"no work tree may have")
    refused("an object that is not there", "checkout",
            commit((b"100644", b"a", script), (b"100644", b"b", "12" * 20)), says=b"is missing")
    refused("an absolute link", "checkout", commit((b"120000", b"a", put(b"blob", b"/etc/passwd"))), says=b"absolute")
    deep = inside
    for _ in range(5000):
        deep = put(b"tree", b"40000 d\0" + bytes.fromhex(deep))
    refused("a deep tree", "checkout", commit((b"40000", b"d", deep)), says=b"deeper")
    for lock in ("index.lock", "HEAD.lock"):
        write(r, ".git/" + lock, b"")
        p = run([WGIT, "checkout", "-b", "locked"], r, ok=False)
        same(lock, (p.returncode, lock.encode() in p.stderr), (1, True))
        os.remove(os.path.join(r, ".git", lock))
        run(["git", "update-ref", "-d", "refs/heads/locked"], r, ok=False)
    write(r, ".gitignore", b"*a" * 40 + b"b\n")
    write(r, "a" * 200, b"")
    same("a slow pattern", wgit(r, "status", "-s"), git(r, "status", "--porcelain"))
    config = os.path.join(r, ".git/config")
    with open(config) as f:
        plain = f.read()
    for name, value in (("preciousObjects", "true"), ("objectFormat", "sha256"), ("refStorage", "reftable"), ("partialClone", "origin")):
        with open(config, "w") as f:
            f.write(plain.replace("= 0", "= 1") + f"[extensions]\n\t{name} = {value}\n")
        p = run([WGIT, "status"], r, ok=False)
        same(name, (p.returncode, name.lower().encode() in p.stderr), (1, True))
    with open(config, "w") as f:
        f.write(plain)


def as_others_left_it(top):
    """What other gits, and their less common commands, leave in a repository."""
    r = os.path.join(top, "left")
    os.mkdir(r)
    git(r, "init", "-q")
    for i in range(4):
        CLOCK[0] += 60
        write(r, "f", b"line\n" * 50 * (i + 1))
        write(r, f"n{i}", b"%d\n" % i)
        git(r, "add", "-A")
        git(r, "commit", "-q", "-m", f"commit {i}")
        if i:
            git(r, "repack", "-q", "-d")
    git(r, "multi-pack-index", "write")
    wgit(r, "repack")
    fsck(r)
    git(r, "repack", "-q", "-a", "-d", "-b")
    wgit(r, "repack")
    fsck(r)
    # A name to be added, files not looked at, and a file system that does not know what runs.
    write(r, "later", b"later\n")
    git(r, "add", "-N", "later")
    agree(r, "add -N")
    git(r, "update-index", "--assume-unchanged", "n0")
    os.remove(os.path.join(r, "n0"))
    same("assume-unchanged", wgit(r, "status", "-s"), git(r, "status", "--porcelain"))
    git(r, "config", "core.fileMode", "false")
    os.chmod(os.path.join(r, "n1"), 0o755)
    same("core.fileMode", wgit(r, "status", "-s"), git(r, "status", "--porcelain"))
    write(r, "g", b"g\n")
    wgit(r, "add", "g")
    wgit(r, "commit", "-m", "not later")
    same("add -N is kept out", b"later" in git(r, "ls-tree", "--name-only", "HEAD"), False)
    fsck(r)
    git(r, "checkout", "-q", "-f", "HEAD")
    # Of a tag and a branch of one name, the branch.
    git(r, "tag", "both", "HEAD~2")
    git(r, "branch", "both", "HEAD~1")
    wgit(r, "checkout", "both")
    same("a branch before a tag", git(r, "status", "--porcelain"), b"")
    # Branches whose files would be each other's directories, one of them packed.
    git(r, "pack-refs", "--all")
    for name in ("both/x", "HEAD"):
        same(f"no branch {name}", run([WGIT, "checkout", "-b", name], r, ok=False).returncode, 1)
    os.makedirs(os.path.join(r, ".git/refs/heads/hollow/deep"))
    wgit(r, "checkout", "-b", "hollow")
    agree(r, "a branch where directories were left")
    shallow = os.path.join(top, "shallow")
    git(top, "clone", "-q", "--depth=2", "file://" + r, shallow)
    same("a shallow clone's log", wgit(shallow, "log"), git(shallow, "log"))
    same("a shallow clone's status", wgit(shallow, "status", "-s"), b"")
    # A merge under way is not walked away from, unless by force.
    git(r, "checkout", "-q", "-f", "main")
    git(r, "merge", "-q", "--no-commit", "--no-ff", "-s", "ours", "--allow-unrelated-histories", git(r, "commit-tree", "-m", "x", "HEAD^{tree}").decode().strip())
    same("a merge under way", run([WGIT, "checkout", "both"], r, ok=False).returncode, 1)
    wgit(r, "checkout", "-f", "both")
    same("it is given up", os.path.exists(os.path.join(r, ".git/MERGE_HEAD")), False)
    agree(r, "after it")


def index_versions(top):
    r = os.path.join(top, "texts")
    for v in ("4", "3", "2"):
        git(r, "update-index", "--index-version", v)
        write(r, "t0003", b"changed " + v.encode())
        agree(r, f"index version {v}")
        wgit(r, "add", "t0003")
        agree(r, f"index version {v}, written")
    git(r, "pack-refs", "--all")
    agree(r, "names packed")


def damaged(top):
    """Nothing damaged brings wgit down: an error, never a panic or a signal."""
    r = os.path.join(top, "texts")
    git(r, "gc", "-q")
    packs = os.path.join(r, ".git/objects/pack")
    rand = random.Random(3)
    head = git(r, "rev-parse", "HEAD^{tree}").decode().strip()
    for name in sorted(os.listdir(packs)):
        if not name.endswith((".pack", ".idx")):
            continue
        path = os.path.join(packs, name)
        os.chmod(path, 0o644)
        with open(path, "rb") as f:
            good = f.read()
        for i in range(60):
            bad = bytearray(good)
            for _ in range(1 + i % 30):
                bad[rand.randrange(len(bad))] = rand.randrange(256)
            if i % 7 == 0:
                bad = bad[:rand.randrange(len(bad))]
            with open(path, "wb") as f:
                f.write(bad)
            p = run([WGIT, "diff", "HEAD~", "HEAD"], r, ok=False)
            same("a damaged pack", (p.returncode in (0, 1), b"panic" in p.stderr), (True, False))
        with open(path, "wb") as f:
            f.write(good)
    same("mended", wgit(r, "cat-file", "-p", head), git(r, "cat-file", "-p", head))


def a_real_repository(top, source):
    r = os.path.join(top, "real")
    git(top, "clone", "-q", "--no-checkout", source, r)
    same("its log", wgit(r, "log"), git(r, "log"))
    ids = git(r, "log", "--no-merges", "--format=%H").decode().split()
    rand = random.Random(5)
    for id_ in rand.sample(ids[:-1], min(100, len(ids) - 1)):
        same(f"the patch of {id_}", wgit(r, "diff", id_ + "~", id_), git(r, "diff", id_ + "~", id_))
    reads_all(r, 200)
    wgit(r, "checkout", "HEAD")
    same("its status", git(r, "status", "--porcelain"), b"")
    for id_ in rand.sample(ids, 2) + ["HEAD@{2}"]:
        at = git(r, "rev-parse", id_).decode().strip()
        wgit(r, "checkout", at)
        same(f"the files of {at}", git(r, "status", "--porcelain"), b"")
        same(f"status at {at}", wgit(r, "status"), git(r, "status"))
    fsck(r)


TOP = tempfile.mkdtemp(prefix="wgit-")
a_repository_of_its_own(TOP)
names_of_bytes(TOP)
ends_of_texts(TOP)
one_place_two_things(TOP)
made_to_harm(TOP)
as_others_left_it(TOP)
many_texts(TOP, 300)
index_versions(TOP)
damaged(TOP)
if len(sys.argv) > 2:
    a_real_repository(TOP, os.path.abspath(sys.argv[2]))
shutil.rmtree(TOP)
print(f"{checks} checks: wgit and git agree")
