#!/usr/bin/env bash
# Downloads serde-rs/json-benchmark's three inputs into bench/serde/data/ (gitignored) and checks
# them against pinned sha256 sums; a file already present with the right sum is not fetched again.
set -euo pipefail

cd "$(dirname "$0")"
# json-benchmark's master when the sums were taken (2026-11-11); the data has not changed since 2016.
REV=17b13dd2d7a5e5fdd5594e847077932f955b5e2b
BASE=https://raw.githubusercontent.com/serde-rs/json-benchmark/$REV/data
mkdir -p data
while read -r sum name; do
    if [ -f "data/$name" ] && echo "$sum  data/$name" | sha256sum -c --status; then
        continue
    fi
    curl -sfL -o "data/$name.part" "$BASE/$name"
    if ! echo "$sum  data/$name.part" | sha256sum -c --status; then
        echo "fetch.sh: $name does not match its pinned sha256" >&2
        rm -f "data/$name.part"
        exit 1
    fi
    mv "data/$name.part" "data/$name"
done <<'EOF'
f83b3b354030d5dd58740c68ac4fecef64cb730a0d12a90362a7f23077f50d78 canada.json
a73e7a883f6ea8de113dff59702975e60119b4b58d451d518a929f31c92e2059 citm_catalog.json
a08b769f32b95f426cbc3abafcec65c1a19d3eb544d4ddf320eae142c99efc5d twitter.json
EOF
