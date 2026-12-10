#!/usr/bin/env bash
# Downloads the haystacks and pattern files bench/regex takes from rebar
# (https://github.com/BurntSushi/rebar) into bench/regex/data/ (gitignored) and checks them
# against pinned sha256 sums; a file already present with the right sum is not fetched again.
set -euo pipefail

cd "$(dirname "$0")"
# rebar's master when the sums were taken (2026-11-30).
REV=463d00f31887e84c38467805b9e3122c314b9521
BASE=https://raw.githubusercontent.com/BurntSushi/rebar/$REV/benchmarks
while read -r sum path; do
    out=data/$path
    if [ -f "$out" ] && echo "$sum  $out" | sha256sum -c --status; then
        continue
    fi
    mkdir -p "$(dirname "$out")"
    curl -sfL -o "$out.part" "$BASE/$path"
    if ! echo "$sum  $out.part" | sha256sum -c --status; then
        echo "fetch.sh: $path does not match its pinned sha256" >&2
        rm -f "$out.part"
        exit 1
    fi
    mv "$out.part" "$out"
done <<'EOF'
0d40805f6d02c8fe02bd75945b98911891f707e8ecb939e018446858065d76ea haystacks/opensubtitles/en-sampled.txt
7ffddb21336a1bfb4a9e2df4bb77eea0305c0010a57c5d3c56e0dfead9e80a90 haystacks/opensubtitles/ru-sampled.txt
7d43cc8dfd053b083b809bd7ce7d4a074f2fd24a6b7ec38908b3966f3324fa36 haystacks/rust-src-tools-3b0d4813.txt
806e9aed65037197f1ec85e12be6e8cd870fc5608b4de0fffd990f689f376a73 haystacks/wild/UnicodeData-15.0.0.txt
242ec73a70f0a03dcbe007e32038e7deeaee004aaec9a09a07fa322743440fa8 haystacks/sherlock.txt
0d223554e54ce6bfb34bbb3aa510a4a0941a3856882c64b0d971cc6b10f893bf regexes/wild/date.txt
3f1c1df738d353947bd3f10bf34234305a024a2bcd46abaee6ba5d0d6f6d6788 regexes/wild/ucd-parse.txt
b42a35cadcffd7bbd7198ac80f20dfc026b3e4e1994bdff5bdc52e72c828545a regexes/wild/url.txt
EOF
