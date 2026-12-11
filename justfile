# Developer entry points; docs/commands.md explains each. Three tiers (docs/process.md §8):
# `quick` while editing, `check` before a merge batch lands, `deep` once at a round's end.

# The per-user cache the suites' processes use (`XDG_CACHE_HOME`): the tree's own, so a gate
# neither reads nor fills the user's (kept checks, runtime objects; docs/commands.md).
test_cache := justfile_directory() / "target" / "test-cache"

# Tier 1, the edit loop: the corpus, spec, examples, CLI, formatter, law tests, a 600-program
# generator sweep, a 1000-mutant fuzzer smoke, the harness lint and its line budget's test
# (scripts/harness_test.sh) and its guarantees check's (scripts/guarantees_test.sh, seconds), the landing recipe's test (scripts/land_test.sh, seconds), `linearize`'s (scripts/linearize_test.sh, a second),
# scripts/metrics.py's (scripts/metrics_test.sh, a second) and `weir-mutants`' refusal of a tmpfs
# `TMPDIR` (scripts/weir_mutants_test.sh, a second), the hand-off gate's
# (scripts/handoff_test.sh, a second), the records fold's (scripts/records_test.sh, seconds) and
# rule 30's refusal of an incremental optimized build (build.rs; scripts/rule30_test.sh, seconds), the benches'
# `perf stat` reading on a hybrid CPU's output (scripts/perf_counted_test.sh, a second), in the `gate` profile
# `check` uses (optimized,
# assertions and overflow checks on, not incremental; decision 6901), whose build `check` then
# reuses. Measured at ae8ecb27c on 4 cpus of a loaded host: a one-line edit's rebuild is ~860
# CPU-s against the debug build's ~185, and the suites ~1,270 CPU-s against ~7,280, so the edit
# costs about 10 min in place of 32 (whole, with the rebuild, 324–348 s on 8 cpus). With
# patterns, only the corpus and surface cases whose name contains one, with their counts,
# failing when none matches: `just quick shape-write R-guard`; that runs in the debug build,
# whose rebuild is the cost when a few cases run.
quick *pats:
    #!/usr/bin/env bash
    set -euo pipefail
    # The last line names the result, so a run read through `tail` cannot lose it (rule 12). A
    # signal reaches the EXIT trap with `$?` still 0, so a killed run exits through its own code.
    trap 'exit 143' TERM; trap 'exit 130' INT
    trap 'c=$?; if [ "$c" = 0 ]; then echo "quick: ok"; else echo "quick: FAILED (exit $c)" >&2; fi' EXIT
    export XDG_CACHE_HOME={{test_cache}}
    quiet() { grep -vE '^(ok   |running |test .* ok$|test result: ok|\.*$)|^(generate|mutate): (io )?(rejected|accepted|drawn|per-operator|slowest|most CPU)|^manifest: |^(corpus|surface|examples|std_demand): [0-9]+ passed, 0 failed$|^std_demand: [0-9]+ std items ' || true; }
    if [ -n "{{pats}}" ]; then
        status=0
        out=$(cargo test -q --test corpus --test surface -- {{pats}} 2>&1) || status=$?
        grep -vE '^(ok   |running |test result: ok|\.*$)|^manifest: ' <<<"$out" || true
        if ! grep -qE '^(corpus|surface): ([1-9][0-9]* passed|[0-9]+ passed, [1-9])' <<<"$out"; then
            echo "quick: no corpus or surface case name contains any of: {{pats}}" >&2
            exit 1
        fi
        exit $status
    else
        # One build, then every suite runs even after another fails (cargo holds no lock while a test
        # binary runs). The lib's wall time is mostly a few threads' (its Hegel laws), so it runs in
        # the background beside the suites that use every core, which run one at a time and niced,
        # so its threads keep their cores: all at once would oversubscribe the cores and stretch
        # wall-clock limits (process.md §8).
        suites=(lib corpus surface spec examples cli fmt generate mutate std_base std_demand)
        args() { if [ "$1" = lib ]; then echo --lib; else echo --test "$1"; fi; }
        # `gate` is optimized: never incremental (decision 3859), even where the caller exports
        # CARGO_INCREMENTAL=1, which overrides the profile's `incremental = false`.
        export CARGO_INCREMENTAL=0
        cargo test -q --profile gate --no-run $(for s in "${suites[@]}"; do args $s; done)
        dir=target/quick && rm -rf "$dir" && mkdir -p "$dir"
        run() { local t=$SECONDS rc=0; "${@:2}" cargo test -q --profile gate $(args $1) >"$dir/$1.out" 2>&1 || rc=$?; echo "$rc $((SECONDS - t))" >"$dir/$1.rc"; }
        status=0 times=()
        show() {
            local rc secs; read -r rc secs <"$dir/$1.rc"; times+=("$1 ${secs}s")
            quiet <"$dir/$1.out"
            if [ "$rc" != 0 ]; then echo "quick: $1 FAILED (exit $rc)" >&2; status=1; fi
        }
        run lib &
        for s in corpus surface spec examples cli fmt generate mutate std_demand; do run $s nice -n 5; show $s; done
        # std's base against its reference over a fixed sample of 20 loads; `check` and `land` run all.
        run std_base env WEIR_STD_BASE_N=20 nice -n 5; show std_base
        wait
        show lib
        echo "quick: ${times[*]}"
        # The harness lint reads the maintainers' records, linked in from outside the repository;
        # without them, only its docs/guarantees.md check applies.
        if [ -e docs/agent/rules.md ]; then python3 scripts/harness.py lint; else python3 scripts/guarantees.py --check; fi
        scripts/harness_test.sh
        scripts/guarantees_test.sh
        scripts/land_test.sh
        scripts/linearize_test.sh
        scripts/metrics_test.sh
        scripts/weir_mutants_test.sh
        scripts/handoff_test.sh
        scripts/records_test.sh
        scripts/rule30_test.sh
        scripts/perf_counted_test.sh
        # A format error refuses the branch's `just land`; the branch sees it here first.
        cargo fmt --check
        exit $status
    fi

# The route matrices `land` (when the merge changes src/check/) and `handoff <base>` run
# (decisions 8260, 8269, 8462, 10056).
check_matrices := "depth handle-copy state-handle op-result op-result-field loan-lent loan-hunt loan-handle-field holder-write entry-identity entry-hunt entry-child entry-exit product"

# A stream's hand-off gate from one command (docs/agent/rules.md 38, 46): format, lints, every
# test binary, `quick`, and, given the stream's base, the mutation pass over the src/ lines
# changed since it. Every step runs whatever an earlier one found; the first line names the
# commit gated, the last the result and the failed steps. Logs: target/handoff/<step>.log.
handoff base="" jobs="":
    #!/usr/bin/env bash
    set -uo pipefail
    trap 'exit 143' TERM; trap 'exit 130' INT
    export CARGO_INCREMENTAL=0 XDG_CACHE_HOME={{test_cache}}
    dir=target/handoff && rm -rf "$dir" && mkdir -p "$dir"
    failed=()
    step() {
        local name=$1 rc=0; shift
        "$@" >"$dir/$name.log" 2>&1 || rc=$?
        echo "handoff: $name exit=$rc (log $dir/$name.log)"
        [ "$rc" = 0 ] || failed+=("$name")
    }
    dirty=""; git diff --quiet && git diff --cached --quiet || dirty=" with uncommitted changes"
    echo "handoff: gating $(git rev-parse --short HEAD)$dirty"
    step fmt cargo fmt --check
    step clippy cargo clippy --all-targets -- -D warnings
    step tests cargo test --profile gate --no-fail-fast
    step quick just quick
    if [ -z "{{base}}" ]; then
        echo "handoff: no base given, so no mutation pass, no model build and no matrices: a branch that changes src/ or model/ owes \`just handoff <base>\`"
    elif git diff --quiet "{{base}}" -- model; then
        echo "handoff: model/ unchanged since {{base}}, no model build"
    else
        step model just model
        step model-diff env MODEL_DIFF_PIN=1 just model-diff
    fi
    # The matrices `just land` runs for a src/check/ change (decision 10056).
    if [ -z "{{base}}" ]; then
        :
    elif git diff --quiet "{{base}}" -- src/check scripts/matrices.py tests/matrices; then
        echo "handoff: src/check/ and the matrices unchanged since {{base}}, no matrices"
    else
        step matrices env -u WEIR just matrices {{check_matrices}}
    fi
    # The wasm crate `just playground` builds constructs the CLI's types; no other step compiles it
    # (decision 10057). `--target`: playground/.cargo/config.toml is read only from that directory.
    if [ -z "{{base}}" ]; then
        :
    elif git diff --quiet "{{base}}" -- src std Cargo.toml Cargo.lock playground; then
        echo "handoff: src/, std/, Cargo.toml, Cargo.lock and playground/ unchanged since {{base}}, no playground check"
    else
        step playground cargo check -q --release --manifest-path playground/Cargo.toml --target wasm32-unknown-unknown
    fi
    if [ -z "{{base}}" ]; then
        :
    elif git diff --quiet "{{base}}" -- src; then
        echo "handoff: no src/ line changed since {{base}}: no mutation pass"
    else
        step mutants just mutants-diff "{{base}}" {{jobs}}
    fi
    if [ ${#failed[@]} = 0 ]; then echo "handoff: ok"; else echo "handoff: FAILED (${failed[*]})" >&2; exit 1; fi

# Tier 2, before every commit (docs/process.md): no merge markers, the harness lint and its line
# budget's test, the guarantees check's test, the landing recipe's test, scripts/metrics.py's and `weir-mutants`' tmpfs
# refusal's, rule 30's build refusal's (scripts/rule30_test.sh), the benches' `perf stat` reading's (scripts/perf_counted_test.sh), rules 19's and 33's checks at the call (`rule19-test`), the playground's page-state tests (node), format, lints, every
# suite, the stable build, the release
# generator sweep, the route matrices' samples (`matrices --gate`: 281 CPU-s at the base, decision
# 7665) and their driver's selftest (an unparsed program fails it, decision 8220), the mutation
# fuzzer's fixed set (`mutate-set`: the same mutants every run, so a clean run
# does not depend on machine speed), the Lean proofs and
# the model/weir differential. Every suite runs in the `gate` profile (optimized, assertions and
# overflow checks on; decision 4571), whose generator sweep takes the 600 seeds after the release
# sweep's 6000, so neither repeats the other.
check:
    ! git grep -nE '^(<<<<<<<|>>>>>>>)( |$)'
    if [ -e docs/agent/rules.md ]; then python3 scripts/harness.py lint; else python3 scripts/guarantees.py --check; fi
    scripts/harness_test.sh
    scripts/guarantees_test.sh
    scripts/land_test.sh
    scripts/metrics_test.sh
    scripts/weir_mutants_test.sh
    scripts/handoff_test.sh
    scripts/records_test.sh
    scripts/rule30_test.sh
    scripts/perf_counted_test.sh
    just rule19-test
    just playground-test
    cargo fmt --check
    cargo clippy --all-targets -- -D warnings
    # Optimized builds are never incremental (decision 3859); a line prefix, since a caller's
    # CARGO_INCREMENTAL=1 overrides the profiles' `incremental = false`.
    CARGO_INCREMENTAL=0 WEIR_GEN_START=6000 XDG_CACHE_HOME={{test_cache}} cargo test -q --profile gate
    CARGO_INCREMENTAL=0 just stable
    CARGO_INCREMENTAL=0 XDG_CACHE_HOME={{test_cache}} cargo test -q --release --test generate
    WEIR= CARGO_INCREMENTAL=0 just matrices --gate
    python3 scripts/matrices.py selftest
    CARGO_INCREMENTAL=0 just mutate-set
    just model
    just model-diff
    @echo "check: ok"

# The integrator's merge of one branch (docs/agent/rules.md 10, decision 7600). Every step that can
# make master red runs first on the merge, committed in the landing tree (`<repository>-landing`,
# a worktree beside the checkout that only this recipe writes): format, harness lint, release
# build, the blessing of the std interfaces, corpus.md and rule-examples.md and the model's pin
# (`model/inside.txt`), the model's proofs (`just model`) when the merge changes model/ (rule 29:
# model-diff builds only `kw`), model-diff, `kw` against weir over the route matrices
# (`model-matrices-diff`) when the merge changes the model, the checker or a matrix, the native
# accept differential when accept cases changed, the
# route matrices the merge adds or changes (and the loan, entry and product ones when src/check/ changed),
# every test binary when src/, std/ or tests/ changed, and `mutate-set` when the merge changes
# what the fixed mutation set reads (rule 47). A blessing that moves a file fails the
# landing: the branch merges master and blesses in its own worktree, where the moved interface is
# reviewed. Only a merge that passes every step is fast-forwarded onto the checkout. The mutation
# pass owed (`mutants-owed`), whose survivors are test gaps, not a red master, runs on the merge in
# the landing tree while it is gated and is recorded in the checkout after the fast-forward; a
# failed gate stops it, and nothing of it is recorded (decision 10612).
# A step starts once what it reads is written, not once the step before it ended (decision 10610):
# after the format and the lint, the release build beside the mutation pass; after the build, the
# blessing beside the model's steps; after the blessing (its moved files read first), every other
# step, each test binary on its own (decision 10611). The cpus are the caller's affinity mask
# (decision 10613), and no step's tests share theirs: a mutation pass with mutants to run holds
# half of them; each test binary, matrix run, `model-matrices-diff` and the native differential
# holds cpus of the rest, as scripts/land_sched.py plans (decision 12350); the builds and the
# model's steps share the cpus no step holds; `mutate-set` starts last, once nothing else is
# queued, and takes every cpu freed after.
land branch jobs="": _tmpdir-on-disk _host-room
    #!/usr/bin/env bash
    set -uo pipefail
    # An edit given a relative path from another worktree lands here (rule 19); merge only a clean tree.
    git diff --quiet && git diff --cached --quiet || { echo "land: the checkout has uncommitted changes (an edit meant for another worktree? rule 19); commit or move them first" >&2; git status --short --untracked-files=no >&2; exit 1; }
    # Gating in a scratch worktree, not `merge --no-commit` here: a kill at any point leaves the
    # checkout at its commit and clean, the half-gated merge only in the landing tree (decision 7600).
    common=$(cd "$(git rev-parse --git-common-dir)" && pwd)
    top=$(git rev-parse --show-toplevel)
    tree="${common%/.git}-landing" logs="${common%/.git}-landing/target/land"
    state="$common/weir-land.state"
    # The lock's descriptor passes to every step, so a step that outlived a killed landing holds it.
    exec 9>"$common/weir-land.lock"
    flock -n 9 || { echo "land: another landing holds $common/weir-land.lock (\`fuser -v\` on it names its processes); land once it ends" >&2; exit 1; }
    # The cpus and the jobs: started, reaped, handed cpus (`running` holds them by process group).
    source "{{justfile_directory()}}/scripts/land_dispatch.sh"
    if [ -s "$state" ]; then
        read -r pb ps pm <"$state"
        if [ -n "${pm:-}" ] && git merge-base --is-ancestor "$pm" HEAD; then
            echo "land: the landing of $pb was interrupted in its mutation pass; it is merged (${pm:0:8}), and this landing's pass covers its lines (refs/weir/mutated did not move)" >&2
        else
            echo "land: the landing of $pb onto ${ps:0:8} was interrupted before its merge reached the checkout; nothing of it was committed here, and its landing tree is reset now" >&2
        fi
    fi
    start=$(git rev-parse HEAD) cur=$(git symbolic-ref --short -q HEAD || true)
    m=""
    halt() { local p; for p; do kill -TERM -- "-$p" 2>/dev/null || kill -TERM "$p" 2>/dev/null; done; }
    interrupted() {
        # With `jobs -p`, a step forked as the signal came, before `running` names it.
        local p g=("${!running[@]}" $(jobs -p))
        halt "${g[@]}"
        # A process that finishes its work on SIGTERM (`weir explore` stops between two paths)
        # holds the lock until it ends: ten seconds for every step's group to empty, then SIGKILL,
        # so the next landing can start once this one has exited.
        for _ in $(seq 100); do pgrep -g "$(IFS=,; echo "${g[*]}")" >/dev/null || break; sleep 0.1; done
        for p in "${g[@]}"; do kill -KILL -- "-$p" 2>/dev/null; done
        if [ -n "$m" ] && git merge-base --is-ancestor "$m" HEAD; then
            echo "land: interrupted in the mutation pass; {{branch}} is merged (${m:0:8}), and the next \`just land\` or \`just mutants-owed\` runs the pass" >&2
        else
            echo "land: interrupted; the checkout stays at ${start:0:8}, {{branch}} is not merged into it" >&2
        fi
        exit 143
    }
    trap interrupted TERM INT
    echo "{{branch}} $start" >"$state"
    # The landing tree: made once (its target/ and model/.lake then serve every landing), reset here.
    if [ -e "$tree" ]; then
        [ "$(cd "$(git -C "$tree" rev-parse --git-common-dir 2>/dev/null || echo /nonexistent)" 2>/dev/null && pwd)" = "$common" ] || { rm -f "$state"; echo "land: $tree is not this repository's landing tree; move it away" >&2; exit 1; }
        git -C "$tree" reset -q --hard && git -C "$tree" clean -fdq && git -C "$tree" checkout -q --detach "$start" || { rm -f "$state"; echo "land: cannot reset the landing tree $tree" >&2; exit 1; }
    else
        git worktree prune && git worktree add -q --detach "$tree" "$start" || { rm -f "$state"; echo "land: cannot create the landing tree $tree" >&2; exit 1; }
    fi
    [ -e "$tree/model/.lake" ] || [ ! -d "$top/model/.lake" ] || cp -a --reflink=auto "$top/model/.lake" "$tree/model/"
    rm -rf "$logs" && mkdir -p "$logs/cpu"
    msg="Merge branch '{{branch}}'"
    case $cur in master|main|"") ;; *) msg="$msg into $cur" ;; esac
    git -C "$tree" merge -q --no-ff -m "$msg" "{{branch}}" >"$logs/merge.log" 2>&1 || { git -C "$tree" merge --abort 2>/dev/null; rm -f "$state"; echo "land: {{branch}} does not merge cleanly here; merge master into the branch in its own worktree, gate it there, then land" >&2; exit 1; }
    m=$(git -C "$tree" rev-parse HEAD)
    echo "{{branch}} $start $m" >"$state"
    # Which steps run, from what the merge changes. Each is numbered here, in the order its log
    # (target/land/<n>.log) and its failure are listed whatever order the steps end in.
    changed() { ! git -C "$tree" diff --quiet HEAD^1 HEAD -- "$@"; }
    dirs=$(git -C "$tree" diff --name-only HEAD^1 HEAD -- tests/matrices | sed -n 's|^tests/matrices/\([^/]*\)/.*|\1|p' | sort -u | while read -r d; do [ ! -d "$tree/tests/matrices/$d" ] || echo "$d"; done)
    declare -A num=() what=()
    n=0
    plan() { num[$1]=$((++n)) what[$1]=$2; }
    plan fmt "cargo fmt --check"
    plan lint "just harness lint"
    plan build "cargo build --release"
    plan bless "the blessing (weir interface --bless std/*.weir; WEIR_BLESS=1 cargo test --test spec)"
    # The wasm playground crate constructs the CLI's types (src/cli.rs) and is built by no other
    # step (decision 10057: master c4483be04 broke it); its own target dir, playground/target.
    ! changed src std Cargo.toml Cargo.lock playground || plan play "cargo check --release --manifest-path playground/Cargo.toml --target wasm32-unknown-unknown"
    # The proofs on the merge (rule 29): two proof branches each built alone merge unbuilt, and
    # model-diff builds only `kw` (round r8100: a 137 s landing; `just model` after took 634 s).
    ! changed model || plan model "just model"
    # A branch's cases entering the model's fragment move model/inside.txt; a disagreement fails here.
    plan mdiff "MODEL_DIFF_PIN=1 just model-diff"
    # `kw` against weir over the route matrices' programs inside Kernel W (decision 8160), on the
    # proofs' and model-diff's builds: a merge moving the model, the checker or a matrix makes a
    # row of model/matrix-disagreements.txt stale or a new one appear (round r8100: stale three
    # times between `deep`s). Whole when the model, the checker or the matrices' driver changed
    # (586 s wall, 5,187 CPU-s on 10 hyperthreads at 7c2bb87c9, 232,401 programs, weir and `kw`
    # built; decision 8173); over the matrices whose directory the merge adds or changes when
    # only they do.
    mmd=$(echo $dirs)
    if changed model src/check scripts/matrices.py; then mmd=""; plan mmd "just model-matrices-diff"
    elif [ -n "$mmd" ]; then plan mmd "just model-matrices-diff $mmd"; fi
    # Every accept case runs natively too; a case reading the interpreter's address model fails here.
    ! changed tests/corpus/accept || plan native "cargo test --release --test native corpus_accept_differential"
    # The route matrices on this build: every one whose directory the merge adds or changes,
    # and the loan, entry and product matrices when the checker changed (609 CPU-s at the base,
    # and the product's 831 more at 68f713bf0, cold on 4 cpus, with its widened values,
    # decisions 8260, 8269, 8462).
    mats=$(echo $dirs); ! changed src/check || mats=$(echo {{check_matrices}} $dirs)
    [ -z "$mats" ] || plan mats "just matrices $mats"
    # Every suite, not the ones a stream chose to run: a landing that skips one lands what only
    # `--test metamorphic` or another unrun binary sees (decision 7327).
    ! changed src std tests || plan tests "cargo test --profile gate --no-fail-fast"
    # The fixed mutation set on the merge (rule 47): each added case moves its sample, so a
    # branch's clean run says nothing of the merge (round r7820: master red on `check` from
    # c068a9f1d to 67ebfcac, decision 8060). It runs when the merge changes what the set reads:
    # the crate and its std, the seeds (tests/mutator's `load_seeds`: the corpus, tests/std,
    # docs/core-examples.md, `common::example_files("w")`) and the fuzzer and its oracle.
    ! changed src std Cargo.toml Cargo.lock tests/mutate.rs tests/mutator tests/generator/judge.rs tests/common tests/corpus tests/std docs/core-examples.md examples/core tests/examples-extra || plan mutset "just mutate-set"
    plan pass "just mutants-owed"

    # What each job that holds cpus spent at the last landing, kept beside the lock so a new
    # landing tree plans with the old one's; the binaries' share is planned before they are built.
    costs=$common/weir-land-costs
    costs_read "$costs"
    tcost=0
    for k in "${!cost[@]}"; do [ "${k#t:}" = "$k" ] || tcost=$((tcost + cost[$k])); done

    # `start <id> <cpus>`: step <id>, or test binary `t:<name>`, in the landing tree on those cpus,
    # in its own process group, its output in target/land/<n>.log (a binary's in <n>/<name>.log).
    cap=$logs/${num[tests]:-0} tlog=$logs/${num[tests]:-0}.log
    start() {
        local id=$1 cpus=$2 log=$logs/${num[$1]:-}.log
        case $id in
            fmt) set -- cargo fmt --check ;;
            lint) set -- python3 scripts/harness.py lint ;;
            build) set -- env RUSTC_WRAPPER= cargo build -q --release ;;
            bless) set -- bash -c 'for f in std/*.weir; do target/release/weir interface --bless "$f" >/dev/null || exit 1; done; WEIR_BLESS=1 RUSTC_WRAPPER= cargo test -q --release --test spec' ;;
            play) set -- env RUSTC_WRAPPER= cargo check -q --release --manifest-path playground/Cargo.toml --target wasm32-unknown-unknown ;;
            model) set -- just model ;;
            mdiff) set -- env MODEL_DIFF_PIN=1 just model-diff ;;
            mmd) set -- just model-matrices-diff $mmd ;;
            native) set -- env RUSTC_WRAPPER= cargo test -q --release --test native corpus_accept_differential ;;
            mats) set -- env -u WEIR just matrices $mats ;;
            # Builds the binaries and records how cargo runs each (the runner), running none.
            tests) set -- env RUSTC_WRAPPER= CARGO_INCREMENTAL=0 XDG_CACHE_HOME="$tree/target/test-cache" WEIR_LAND_CAPTURE="$cap/run" cargo test -q --profile gate --no-fail-fast --config "target.$host.runner = ['$logs/runner']" ;;
            # `mutate-set`'s test binary built while it waits for cpus; no verdict (its own build
            # repeats a failure), its log beside its step's.
            mutbuild) log=$logs/${num[mutset]}.build.log; set -- env RUSTC_WRAPPER= CARGO_INCREMENTAL=0 cargo test -q --release --no-run --test mutate ;;
            # Its workers fixed now (`WEIR_MUT_JOBS`), while its cpus grow (`dispatch`).
            mutset) set -- env RUSTC_WRAPPER= CARGO_INCREMENTAL=0 WEIR_MUT_JOBS="$mjobs" just mutate-set ;;
            pass) set -- just -q _mutants-pass "$from" "$m" "{{jobs}}" ;;
            t:*) start_bin "$id" "$cpus"; return ;;
        esac
        launch "$id" "$cpus" "$tree" "$log" "$@"
    }
    # The jobs that hold cpus, as `plan` decides (`pending`: the binaries' cost while they are
    # built). Then `mutate-set` (decision 10613), once no job is queued or can still be: its
    # 130,000 mutants are judged alike at any worker count and speed while each worker gets a third
    # of a cpu (tests/mutate.rs gives a starved one ten times its 30 s), so it starts with
    # `mjobs` workers, one a cpu of the mask as many as free memory holds at 1.5 GiB each
    # (tests/mutate.rs `default_jobs`), on a third of that many cpus at least, and takes every cpu
    # freed after, up to one a worker, its processes re-pinned.
    dispatch() {
        local p k mem cg
        pending=0
        [ -z "${num[tests]:-}" ] || [ -n "${rc[tests]+x}" ] || pending=$tcost
        hand_out
        [ ${#queue[@]} = 0 ] && [ ${#free[@]} -gt 0 ] && [ -n "${rc[bless]+x}" ] || return 0
        { [ -z "${num[tests]:-}" ] || [ -n "${rc[tests]+x}" ]; } && { [ -z "${num[mmd]:-}" ] || [ -n "${rc[mdiff]+x}" ]; } || return 0
        if [ -n "${mwait:-}" ]; then
            mem=$(( $(awk '/^MemAvailable:/ { print $2 }' /proc/meminfo) * 1024 ))
            cg=/sys/fs/cgroup$(sed -n 's/^0:://p' /proc/self/cgroup)
            if [ -r "$cg/memory.max" ] && [ "$(cat "$cg/memory.max")" != max ]; then
                k=$(( $(cat "$cg/memory.max") - $(cat "$cg/memory.current") + $(awk '/^inactive_file / { print $2 }' "$cg/memory.stat") ))
                [ "$k" -ge "$mem" ] || mem=$k
            fi
            mjobs=$(( mem / (3 << 29) )); [ "$mjobs" -ge 1 ] || mjobs=1; [ "$mjobs" -le ${#cpus[@]} ] || mjobs=${#cpus[@]}
            [ ${#free[@]} -ge $(( (mjobs + 2) / 3 )) ] || [ "$holding" = 0 ] || return 0
            k=${#free[@]}; [ "$k" -le "$mjobs" ] || k=$mjobs
            take "$k"; held[mutset]=$got holding=$((holding + 1)) mwait=""
            start mutset "$got"
        elif [ -n "${pid_of[mutset]:-}" ] && [ -z "${rc[mutset]+x}" ]; then
            k=$(( mjobs - $(tr -cd , <<<"${held[mutset]}" | wc -c) - 1 ))
            [ "$k" -gt 0 ] || return 0
            [ "$k" -le ${#free[@]} ] || k=${#free[@]}
            take "$k"; held[mutset]+=",$got"
            for p in $(pgrep -g "${pid_of[mutset]}"); do taskset -apc "${held[mutset]}" "$p" >/dev/null 2>&1; done
        fi
    }
    # More than the mutation pass still running or queued.
    gating() { local p; [ ${#queue[@]} = 0 ] && [ -z "${mwait:-}" ] || return 0; for p in "${!running[@]}"; do [ "${id_of[$p]}" = pass ] || return 0; done; return 1; }
    passing() { [ -n "${pid_of[pass]:-}" ] && [ -z "${rc[pass]+x}" ]; }
    fail=() queue=() holding=0 tfail=() tleft=0
    # `failed <key> <text>`: a failure, listed in its key's order (a step's number, tenfold).
    failed() { fail+=("$(printf '%05d' "$1") $2"); }
    judged() { [ "${rc[$ended]}" = 0 ] || failed $((num[$ended] * 10)) "${what[$ended]} (exit ${rc[$ended]}; log $logs/${num[$ended]}.log)"; }
    # The test step's end, once its last binary's: failed if its build or any binary did.
    tested() {
        local r=${rc[tests]}
        [ "$r" != 0 ] || [ ${#tfail[@]} = 0 ] || r=101
        [ "$r" = 0 ] || failed $((num[tests] * 10)) "${what[tests]} (exit $r; log $logs/${num[tests]}.log${tfail[*]:+; failed: ${tfail[*]}})"
    }

    # The seconds-long checks first; a failure there stops before the build and the mutation pass.
    for id in fmt lint; do start "$id" "$all"; reap; judged; done
    from=""
    if [ ${#fail[@]} = 0 ]; then
        # The mutation pass (decision 10612), from the merge's start: its driver writes mutants.out
        # here, seeded with the checkout's (the killers it reads first), and nothing of it is
        # recorded until the merge lands. With mutants to run it holds half the cpus.
        from=$(git rev-parse -q --verify refs/weir/mutated)
        if [ -n "$from" ]; then
            rm -rf "$tree/mutants.out" "$tree/mutants.out.old"
            [ ! -d "$top/mutants.out" ] || cp -a --reflink=auto "$top/mutants.out" "$tree/"
            touch "$logs/pass.stamp"
            if git -C "$tree" diff --quiet "$from" "$m" -- src mutants/exclude.toml || [ $(( ${#cpus[@]} / percore )) -lt 2 ]; then
                start pass "$all"
            else
                take $(( ${#cpus[@]} / percore / 2 * percore )); held[pass]=$got pool=$(loose); start pass "$got"
            fi
        fi
        start build "$(loose)"
        until [ -n "${rc[build]+x}" ]; do reap; done
        ended=build; judged
    fi
    if [ ${#fail[@]} = 0 ]; then
        if [ -n "${num[tests]:-}" ]; then
            host=$(cd "$tree" && rustc -vV | sed -n 's/^host: //p')
            mkdir -p "$cap/run"
            runner "$logs/runner"
        fi
        start bless "$(loose)"
        if [ -n "${num[model]:-}" ]; then start model "$(loose)"; else start mdiff "$(loose)"; fi
        while gating; do
            reap
            case $ended in
                "" | pass | mutbuild) ;;
                tests)
                    # Every binary cargo would have run, run as cargo would have, each on cpus of
                    # its own; the doc tests ran in the step itself.
                    queue_bins "$tree"
                    [ "$tleft" != 0 ] || tested
                    ;;
                t:*)
                    bin_ended
                    [ "$tleft" != 0 ] || tested
                    ;;
                *) judged ;;
            esac
            case $ended in
                model) start mdiff "$(loose)" ;;
                bless)
                    # What the blessing moved, read before a step that writes in the tree starts.
                    moved=$(git -C "$tree" status --short)
                    [ -z "${num[play]:-}" ] || start play "$(loose)"
                    [ -z "${num[tests]:-}" ] || start tests "$(loose)"
                    [ -z "${num[mutset]:-}" ] || { mwait=1; start mutbuild "$(loose)"; }
                    queue+=(${num[native]:+native} ${num[mats]:+mats})
                    ;;
                mdiff) queue+=(${num[mmd]:+mmd}) ;;
                mutset)
                    if [ "${rc[mutset]}" != 0 ]; then
                        found=$(grep '^FINDING ' "$logs/${num[mutset]}.log" | sed 's/ -> .*//' | paste -sd';' -)
                        failed $((num[mutset] * 10 + 1)) "the fixed mutation set on the merge (rule 47): ${found:-no FINDING line; see the log}; replay one in $tree with \`WEIR_MUT_SEED=1 WEIR_MUT_REPLAY=<mutant> just mutate\`"
                    fi
                    ;;
            esac
            # Once the blessing and model-diff have both ended: what they moved, the blessing's
            # as read when it ended, the pin's in model/, where no other step writes.
            if [ -z "${checked:-}" ] && [ -n "${rc[bless]+x}" ] && [ -n "${rc[mdiff]+x}" ]; then
                checked=1
                moved=$(git -C "$tree" status --short | while IFS= read -r l; do case ${l:3} in model/*) echo "$l" ;; *) ! grep -qxF -- "$l" <<<"$moved" || echo "$l" ;; esac; done)
                [ -z "$moved" ] || failed $((num[mdiff] * 10 + 5)) "the blessing or the model's pin moved files (a branch blessed against an older master; merge master and bless in its worktree): $(echo $moved)"
            fi
            # A merge that does not land owes no pass: stop it, and its cpus go to the gate.
            [ ${#fail[@]} = 0 ] || ! passing || halt "${pid_of[pass]}"
            dispatch
        done
        # What each job that held cpus spent, its share at the next landing.
        costs_write "$costs"
    fi
    if [ ${#fail[@]} != 0 ]; then
        if passing; then halt "${pid_of[pass]}"; until [ -n "${rc[pass]+x}" ]; do reap; done; fi
        rm -f "$state"
        echo "land: {{branch}} is not merged: the checkout stays at ${start:0:8}; the merge gated is ${m:0:8} in $tree. Fix the branch in its own worktree (merge master into it, gate it there), then land again." >&2
        printf '%s\n' "${fail[@]}" | sort | cut -d' ' -f2- | sed 's/^/land: FAILED: /' >&2
        exit 1
    fi
    # The checkout is what it was when the gating began, or nothing lands.
    if ! { [ "$(git rev-parse HEAD)" = "$start" ] && git diff --quiet && git diff --cached --quiet && git merge -q --ff-only "$m"; }; then
        if passing; then halt "${pid_of[pass]}"; until [ -n "${rc[pass]+x}" ]; do reap; done; fi
        rm -f "$state"; echo "land: FAILED: the checkout moved or changed while {{branch}} was gated; it stays as it is, land again" >&2; exit 1
    fi
    echo "land: {{branch}} merged as ${m:0:8}"
    # The pass, recorded here once it ends as if it had run here: its mutants.out (the one before
    # it to mutants.out.old), then `mutants-owed`'s bookkeeping, its summary closing its log.
    plog=$logs/${num[pass]}.log
    if [ -z "$from" ]; then
        echo "mutants-owed: refs/weir/mutated is unset; give a base" >"$plog"; c=1
    else
        until [ -n "${rc[pass]+x}" ]; do reap; done
        if [ -e "$tree/mutants.out.old" ] || { [ -e "$tree/mutants.out" ] && [ ! -e "$top/mutants.out" ]; }; then
            rm -rf "$top/mutants.out.old"
            [ ! -e "$tree/mutants.out.old" ] || mv "$top/mutants.out" "$top/mutants.out.old"
            rm -rf "$tree/mutants.out.old" && mv "$tree/mutants.out" "$top/"
        fi
        (cd "$top" && just -q _mutants-record "$from" "$m" "${rc[pass]}" "$logs/pass.stamp") >>"$plog" 2>&1; c=$?
    fi
    cat "$plog"
    rm -f "$state"
    [ "$c" = 0 ] || { echo "land: FAILED: {{branch}} is merged; its mutation pass is owed triage (above)" >&2; exit 1; }
    # The merge is of the tip the gating began from; a commit made on the branch meanwhile is not
    # in it (round r10072: a docs commit stayed out, found only when `git branch -d` refused).
    gated=$(git rev-parse "$m^2") now=$(git rev-parse "{{branch}}")
    [ "$gated" = "$now" ] || { echo "land: FAILED: {{branch}} is merged as it was when gating began (${gated:0:8}), but it moved to ${now:0:8} meanwhile; land it again for the commits after (a branch under \`just land\` takes no commits)" >&2; exit 1; }
    echo "land: ok"

# Tier 3, before a work package or a batch of fixes lands (minutes to an hour): `check`, every
# route matrix whole (`check` ran their samples), mutants
# on everything changed since `base`, and the long sweeps and fuzzer runs. The sweeps start
# after the seeds `check` ran (generator 0..6599, native 0..999); the fuzzer's 10 minutes are
# wall clock and reach far past `check`'s fixed set, so new findings belong here. They run on
# `seed`, fresh from /dev/urandom unless given, printed at the start and beside the fuzzer's
# result (`just deep <base> <seed>` reruns it); it reaches that step only (the sweeps are fixed
# ranges, disjoint from `check`'s). `fuzz-smoke` keeps the AFL targets building and running on
# the pinned toolchain. Its mutation step is `mutants-owed`: only what no landing's pass covered
# (decision 4573), every mutant judged (`--no-defer`: a round's last pass defers nothing to a next
# one). `flags` go to it: `just deep <base> <seed> "" --iterate` resumes a stopped
# round gate without retesting what it caught.
deep base seed="" jobs="" *flags: _tmpdir-on-disk _host-room
    #!/usr/bin/env bash
    set -uo pipefail
    # A round gate runs for hours; in the checkout others merge into it blocks every landing and
    # sees their commits mid-run (rule 34; 2026-11-08, 2026-11-11).
    if [ -z "${WEIR_GATE_HERE:-}" ] && [ "$(git rev-parse --git-dir)" = "$(git rev-parse --git-common-dir)" ]; then
        echo "deep: this is the main checkout; gate in a detached worktree (git worktree add --detach ../weir-gate-<base> <commit>, rule 34), or set WEIR_GATE_HERE=1" >&2
        exit 1
    fi
    seed="{{seed}}"
    [ -n "$seed" ] || seed=$(od -An -N4 -tu4 /dev/urandom | tr -d ' ')
    echo "deep: fuzzer seed $seed (\`just deep {{base}} $seed\` reruns it)"
    just check || { echo "deep: \`just check\` failed; nothing after it ran" >&2; exit 1; }
    # Every step after `check` runs whatever an earlier one found, so one run reports every finding.
    failed=()
    step() { local name="$1"; shift; "$@"; local c=$?; [ "$c" = 0 ] || { failed+=("$name (exit $c)"); echo "deep: $name failed (exit $c)" >&2; }; }
    # Every program of every route matrix, where `check` ran list.txt's samples, on check's release
    # build, whose cached results the samples left (decision 7902): at 21e13b48c 172,686 programs,
    # 2,934 CPU-s past the samples' 268 (1,592 s on 2 hyperthreads of a loaded host).
    step "matrices (every program of tests/matrices/list.txt; a HOLE row not in known-holes.txt fails)" env WEIR= CARGO_INCREMENTAL=0 just matrices
    step "mutants-owed" just mutants-owed {{base}} "{{jobs}}" --no-defer {{flags}}
    step "gen 100000 6600" just gen 100000 6600
    step "mutate 600 WEIR_MUT_SEED=$seed (replay: WEIR_MUT_SEED=$seed WEIR_MUT_REPLAY=<i> just mutate 600)" env WEIR_MUT_SEED=$seed just mutate 600
    step "fuzz-smoke" just fuzz-smoke
    step "playground-smoke" just playground-smoke
    step "native differential" env WEIR_NATIVE_START=1000 WEIR_NATIVE_N=5000 cargo test -q --release --test native generated_programs_differential
    step "model-gen-diff 20000" just model-gen-diff 20000
    step "model-frag-diff 20000" just model-frag-diff 20000
    # `kw` against weir over every route matrix's programs inside Kernel W (decision 8160): at
    # d5e0d3018 (the base's weir and `kw`), 177,312 programs, 5,833 inside, 3,476 CPU-s (26 min on
    # 2 hyperthreaded cores); not in `check`, where a sample under a CPU-minute holds about 100
    # programs inside.
    step "model-matrices-diff" just model-matrices-diff
    if [ ${#failed[@]} = 0 ]; then echo "deep: clean (WEIR_MUT_SEED=$seed)"; exit 0; fi
    printf 'deep: FAILED: %s\n' "${failed[@]}" >&2
    exit 1

# The crate builds on stable: nightly (rust-toolchain.toml) is only for the mutants runs' libtest
# flags.
stable:
    cargo +stable check --all-targets

# Build every Lean library, proofs included (no `sorry`: process.md §4), failing on any warning
# (`--wfail`; Lake replays a cached module's warnings, so an unchanged file's still count).
model: _host-room
    cd model && PATH="$HOME/.elan/bin:$PATH" lake build --wfail KW kw
    ! grep -rnw sorry model/KW --include='*.lean'

# Convergence metrics (docs/metrics.md): `just metrics --row` prints the row to append,
# `just metrics --compile` the compile-cost rows (needs `perf`; builds weir with `--profile measure`).
metrics *args:
    python3 scripts/metrics.py {{args}}

# The agent harness (docs/agent/loop.md "Checks"): `just harness lint` (budgets, docs/commands.md's
# and docs/debugging.md's line budget, dead paths, routing, docs/guarantees.md's numbers; in `quick`
# and `check`, with scripts/harness_test.sh and scripts/guarantees_test.sh), `just harness owed <base>` (Close's co-change report and the
# standing rules owed a check), `just harness rules` (sessions citing each standing rule).
harness *args:
    python3 scripts/harness.py {{args}}

# The round's records (docs/agent/loop.md "Close"; scripts/records_test.sh in `quick` and `check`):
# `just records next [n] [--tree <path>…] [--branch <name>…]` (the next free decision number or
# range), `just records check <side-file>…` (a side file's form), `just records fold --round L<N>
# [--dry-run] <side-file>…` (entries into the decision log, backlog items into docs/backlog.md, the
# rest into records-inbox-L<N>.md), `just records placeholders` (also in `just harness lint`).
records *args:
    python3 scripts/records.py {{args}}

# Rules 19's and 33's checks at the call (decision 7903): the tests of the agent-tool extensions in
# the maintainers' records, linked in from outside the repository; nothing to run without them.
rule19-test:
    if [ -d tests/harness ]; then bun test tests/harness/; fi

# The route matrices (tests/matrices/list.txt, scripts/matrices.py): every generated program
# checked, and the monitors run on each accepted one. A HOLE not in tests/matrices/known-holes.txt
# fails, and so does a listed row that no longer fails, a program that does not parse, and the
# audit (decision 8281): a row rejected only by rules outside its generator's `Subject rules:`
# line, a matrix run whole with no accepted program, a generator with no such line.
# `WEIR=<binary>` (default: this tree's release build, built first); `--gate` takes list.txt's
# samples (`just check`, which also runs `scripts/matrices.py selftest`); names select.
matrices *args:
    #!/usr/bin/env bash
    set -euo pipefail
    [ -n "${WEIR:-}" ] || RUSTC_WRAPPER= CARGO_INCREMENTAL=0 cargo build -q --release
    python3 scripts/matrices.py oracle {{args}}

# The matrices' verdict differential (decision 7376): `just matrices-diff <base weir> <new weir>
# [name…]` prints the programs by class and fails on a HOLE the known list does not hold, and on
# any HOLE the base refused.
matrices-diff base new *names:
    python3 scripts/matrices.py diff {{base}} {{new}} {{names}}

# Program-mutation soundness fuzzer (tests/mutate.rs): small AST edits of every accepted program,
# each accepted mutant explored. `just mutate 30` runs 30 s in release; `secs=0` runs the
# 1000-mutant debug smoke. `WEIR_MUT_SEED`, `WEIR_MUT_OPS`, `WEIR_MUT_ONLY`, `WEIR_MUT_REPLAY=<i>`.
# The last line is the run's row of docs/metrics.md's "Fuzzer exposure" table (`scripts/metrics.py
# --fuzz-row`): findings per accepted mutant, or their 95% upper bound when none.
mutate secs="30":
    #!/usr/bin/env bash
    set -uo pipefail
    if [ "{{secs}}" = 0 ]; then cargo test -q --test mutate; else WEIR_MUT_SECS={{secs}} cargo test -q --release --test mutate; fi 2>&1 | python3 scripts/metrics.py --fuzz-row -
    exit "${PIPESTATUS[0]}"

# The commit gate's fixed mutant set: mutants 0..n of `seed` in release, about 2 min here. Mutant
# `i` depends only on (seed, i), so every run judges the same mutants whatever the machine's
# speed or worker count; an exported `WEIR_MUT_SEED` or `WEIR_MUT_SECS` does not reach it. The
# last line is the run's "Fuzzer exposure" row, as `mutate`'s.
mutate-set n="130000" seed="1":
    #!/usr/bin/env bash
    set -uo pipefail
    env -u WEIR_MUT_SECS WEIR_MUT_SEED={{seed}} WEIR_MUT_N={{n}} cargo test -q --release --test mutate 2>&1 | python3 scripts/metrics.py --fuzz-row -
    exit "${PIPESTATUS[0]}"

# Random-program soundness sweep: `just gen 200000 7000000`.
gen n="6000" start="0":
    WEIR_GEN_N={{n}} WEIR_GEN_START={{start}} cargo test --release --test generate

# AFL++ campaign (fuzz/afl.sh) of one target on `jobs` cores for `secs` (0: until interrupted):
# `full`, `io`, `kernel` (generator choice sequences under the soundness oracle), their
# `-accepted` forms (only checker-accepted programs leave coverage, so the queue holds what the
# oracle judges), `weir` and `w` (program text: no panic, `weir fmt`'s invariants, a reanalysed
# edit equal to a cold check, the soundness oracle). Findings in target/afl/<target>/out/*/crashes;
# saved hangs are listed and replayed alone afterwards, as in `fuzz-smoke`.
fuzz target secs="0" jobs=num_cpus():
    fuzz/afl.sh run {{target}} {{secs}} {{jobs}}

# Every AFL target for `secs`, side by side on one core each: fails on a crash, a target that ran
# nothing, or a saved hang (an input past AFL's 10 s) that, replayed alone once the campaign ended
# on the uninstrumented build, still takes over 10 s or crashes; every hang is listed, and one
# that finishes alone is reported as not reproduced. `WEIR_ALLOW_NO_AFL=1` skips it on a host
# without cargo-afl.
fuzz-smoke secs="60":
    fuzz/afl.sh smoke {{secs}}

# Master's history since `upstream` (default `origin/master`, the last push) as plain commits, one
# per landing, each with exactly the files of the merge `just land` gated, so nothing is gated
# again; run in the checkout at the session's end, before the push (decision 14003). `--dry-run`
# prints the plan. scripts/linearize.sh; its test scripts/linearize_test.sh runs in `quick`.
[positional-arguments]
linearize *args:
    scripts/linearize.sh "$@"

# The mutation pass owed (decision 4573): every mutant src/ has that it did not have, or excluded,
# at `refs/weir/mutated`, the last commit a pass covered (shared by every worktree), or at `base`
# when that is newer or the ref unset; the ref then moves to HEAD. A mutant is what it replaces in
# its function and the line it is on, not where (`weir-mutants --since`), so moved code owes
# nothing. `just land` runs it beside each merge's gate, `deep` for what no
# landing covered. Survivors, timeouts and deferred mutants go to mutants.land/<from>-<to>.txt and
# fail the recipe until triaged (process.md §8); a pass that did not run (weir-mutants exit 1 or 4)
# moves nothing. The driver has already rerun every timeout once at a quarter of the jobs
# (decision 9910): one listed after that rerun carries "(rerun after a timeout)"; a survivor whose
# capped target ran only its sample carries "(missed on a sample)", and a mutant left untested
# behind its function's survivor "(deferred behind a survivor of its function)".
# `jobs` is how many mutants run at once (default a quarter of the cores, each test process on
# cores/jobs threads). Flags reach the driver as given, so a `--re` regex may hold spaces.
# Its two halves are recipes of their own because `land` runs them apart (decision 10612): the
# driver in the landing tree while the merge is gated, the bookkeeping in the checkout once the
# merge has reached it; each run with `just -q`, which drops just's own `error: recipe … failed`
# line (not the recipe's output), so a failed pass prints what it printed before the split.
[positional-arguments]
mutants-owed base="" jobs="" *flags: _tmpdir-on-disk
    #!/usr/bin/env bash
    set -uo pipefail
    head=$(git rev-parse HEAD)
    from=$(git rev-parse -q --verify refs/weir/mutated)
    if [ -n "{{base}}" ]; then
        b=$(git rev-parse "{{base}}")
        { [ -z "$from" ] || ! git merge-base --is-ancestor "$b" "$from"; } && from=$b
    fi
    [ -n "$from" ] || { echo "mutants-owed: refs/weir/mutated is unset; give a base" >&2; exit 1; }
    stamp=$(mktemp)
    just -q _mutants-pass "$from" "$head" "$2" "${@:3}"
    just -q _mutants-record "$from" "$head" "$?" "$stamp"

# `mutants-owed`'s driver, over the mutants src/ at `head` (this tree's HEAD) has that it did not
# have at `from`; nothing when src/ and mutants/exclude.toml are as they were at `from`.
[positional-arguments]
_mutants-pass from head jobs="" *flags:
    #!/usr/bin/env bash
    git diff --quiet "$1" "$2" -- src mutants/exclude.toml && exit 0
    just weir-mutants --since "$1" ${3:+-j "$3"} "${@:4}"

# `mutants-owed`'s bookkeeping for the pass from `from` to `head` whose driver exited `c`, in the
# checkout holding that pass's mutants.out (written after the file `stamp`, which it removes).
_mutants-record from head c stamp:
    #!/usr/bin/env bash
    set -uo pipefail
    from="{{from}}" head="{{head}}" c="{{c}}"
    if git diff --quiet "$from" "$head" -- src mutants/exclude.toml; then
        rm -f "{{stamp}}"
        git update-ref refs/weir/mutated "$head"
        echo "mutants-owed: nothing in src/ or mutants/exclude.toml since ${from:0:8}"
        exit 0
    fi
    case $c in
        0|2|3) ;;
        *) rm -f "{{stamp}}"; echo "mutants-owed: weir-mutants exited $c; refs/weir/mutated stays at ${from:0:8}" >&2; exit "$c" ;;
    esac
    git update-ref refs/weir/mutated "$head"
    mkdir -p mutants.land
    out="mutants.land/${from:0:8}-${head:0:8}.txt"
    # A diff with no mutants writes no mutants.out: read only what this run wrote.
    : >"$out"
    if [ mutants.out/outcomes.json -nt "{{stamp}}" ]; then
        lists=()
        for f in rerun sampled missed timeout deferred; do
            [ ! -e "mutants.out/$f.txt" ] || lists+=("mutants.out/$f.txt")
        done
        awk 'FILENAME ~ /rerun/ { r[$0] = 1; next } FILENAME ~ /sampled/ { s[$0] = 1; next }
            FILENAME ~ /deferred/ { print $0 "  (deferred behind a survivor of its function)"; next }
            { print $0 (($0 in r) ? "  (rerun after a timeout)" : "") (($0 in s) ? "  (missed on a sample)" : "") }' \
            "${lists[@]}" >"$out"
    fi
    rm -f "{{stamp}}"
    if [ -s "$out" ]; then
        echo "mutants-owed: $(wc -l <"$out") survivors, timeouts or deferred mutants in ${from:0:8}..${head:0:8}, listed in $out; triage them (docs/process.md §8)" >&2
        exit 1
    fi
    echo "mutants-owed: every mutant of ${from:0:8}..${head:0:8} caught"

# The mutants src/ has that it did not have at `base` (the routine pass after a checker change).
# `just mutants-diff <base> <jobs> --iterate` after a fix skips what the last run over the same
# base caught; never across bases, since mutants.out outlives a round.
[positional-arguments]
mutants-diff base="HEAD" jobs="" *flags: _tmpdir-on-disk
    #!/usr/bin/env bash
    set -uo pipefail
    just weir-mutants --since "$1" ${2:+-j "$2"} "${@:3}"

# Every mutant (~20000 by `cargo mutants --list`; a milestone pass).
mutants jobs="": _tmpdir-on-disk
    just weir-mutants {{ if jobs == "" { "" } else { "-j " + jobs } }}

# The mutation driver (mutants/, decision 6101): cargo-mutants lists the mutants, one `gate` build
# holds them all as mutant schemata, and each mutant runs only the tests that reach its function.
# `just weir-mutants --help` for its flags.
[positional-arguments]
weir-mutants *args: _tmpdir-on-disk
    cargo build -q --release --locked --manifest-path mutants/Cargo.toml
    mutants/target/release/weir-mutants "$@"

# The driver's scratch tree goes under `TMPDIR` (else /tmp), which must be on disk
# (docs/agent/rules.md 21): every recipe that reaches `weir-mutants` (`land`, `deep`, `mutants-owed`,
# `mutants-diff`, `mutants`) depends on this, so a tmpfs one is refused before anything else runs
# (scripts/weir_mutants_test.sh).
_tmpdir-on-disk:
    #!/usr/bin/env bash
    set -euo pipefail
    tmp=${TMPDIR:-/tmp}
    mkdir -p "$tmp"
    if [ "$(stat -f -c %T "$tmp")" = tmpfs ]; then
        echo "TMPDIR ${TMPDIR:-unset, so /tmp,} is on tmpfs, which the mutation pass's scratch trees fill (docs/agent/rules.md 21); put it on disk: TMPDIR=/var/tmp/<round>/<name> just …" >&2
        exit 1
    fi

# Rule 25: btrfs metadata fills while `df` shows room, and a full build then fails with ENOSPC
# (round r9200 at 36.1 of 37.5 GiB). `land`, `deep` and `model` refuse to start above 95 percent
# (`python3 scripts/harness.py host --gate`; scripts/harness_test.sh plants the refusal); off btrfs,
# or without the `btrfs` tool, it says it skipped and passes.
_host-room:
    @python3 scripts/harness.py host --gate

# Line coverage of src/ by the corpus, spec, examples and a generator sweep; unreached lines are
# guaranteed mutation survivors, so read this before a full mutants pass.
coverage n="1500":
    WEIR_GEN_N={{n}} cargo tarpaulin --engine llvm --skip-clean --test corpus --test spec --test examples --test generate --include-files 'src/*' --out Html --output-dir target/coverage

# Kernel model (`model/`) vs `weir` over the corpus cases inside the fragment; fails on any
# disagreement between `KW.check` and `weir check`, a crash, a stuck state reached by a program
# the model's checker or check₂ accepts, or a `KW.check`-accepted case on which a gating reading of
# `ExclInv` fails (`kw --excl-inv`, `KW.ExclRun.Reading.gates`); then the planted test of that
# check and the test of `just certify` (seconds each).
model-diff:
    model/diff.sh
    model/excl-gate-test.sh
    model/certify-test.sh

# Whether the proved checker check₂ certifies a program never stuck, by `certify_sound` alone:
# `weir kernel <file>` into `kw --certify` (model/certify.sh, docs/research/certify.md); exit 0
# certified, 1 not, 2 on a setup failure. A relative path is the caller's.
certify file:
    @cd "{{invocation_directory()}}" && "{{justfile_directory()}}/model/certify.sh" "{{file}}"

# Kernel model vs `weir` over generated programs inside the fragment (seeds start..start+n);
# fails as `model-diff` does, and when no program is inside the fragment.
model-gen-diff n="100000" start="0":
    model/gen-diff.sh {{n}} {{start}}

# As `model-gen-diff`, over the Kernel W fragment's own generator (`WEIR_GEN_FRAGMENT`), whose
# every program is inside the fragment.
model-frag-diff n="20000" start="0":
    WEIR_GEN_FRAGMENT=1 model/gen-diff.sh {{n}} {{start}}

# Kernel model vs `weir` over the route matrices' programs inside the fragment (every matrix, or
# those named): verdict, (rule, line) set, run against weir's unchecked run, stuck, walk and the
# gating readings of `ExclInv` as `model-diff`; fails on a disagreement
# model/matrix-disagreements.txt does not list, on a listed one that no longer occurs
# (`MODEL_MATRICES_PIN=1` rewrites the list, new rows unclassified), and on an accepted program a
# gating reading fails.
model-matrices-diff *names:
    model/matrices-diff.sh {{names}}

# Mutation pass over the model's checks: each `viol` of `KW/Semantics.lean` (`file=check`: each
# `err` of `KW/Check.lean`; `both`) made a no-op in a copy of model/, judged by `kw` over the pinned
# fragment; fails listing the survivors, checks no fragment case observes. Put TMPDIR on disk.
model-mutants file="semantics" jobs=num_cpus():
    RUSTC_WRAPPER= cargo build --release --quiet
    model/mutants.py --file {{file}} --jobs {{jobs}}

# The site (playground/web/, static): the landing page at its root, the browser playground under
# play/ (the wasm engine, the tutorial, the examples) and std's API reference under std/ (`weir
# doc --std`, its style.css given the site's fonts). `just playground-serve` serves it on
# localhost:8000 (Share falls back to links carrying the program); `just playground-dev` serves
# it with the share Worker and a local D1 database. A brotli copy of the engine from an earlier
# build is removed: api.js serves the plain one until `just playground-site` writes it again.
playground: landing
    cd playground && cargo build --release
    cp playground/target/wasm32-unknown-unknown/release/weir_playground.wasm playground/web/play/
    rm -f playground/web/play/weir_playground.wasm.br
    cp docs/tutorial.md playground/web/play/
    rm -rf playground/web/play/examples && for d in . bugs http bank kvstore durable; do mkdir -p playground/web/play/examples/$d && cp examples/$d/*.weir playground/web/play/examples/$d/; done
    cargo build -q --release
    rm -rf playground/web/std && target/release/weir doc --std --out playground/web/std
    printf '@import url("../fonts.css");\n' | cat - playground/web/std/style.css > playground/web/std/style.css.fonts && mv playground/web/std/style.css.fonts playground/web/std/style.css

# The landing page alone (playground/web/index.html), from its template and sample programs
# (playground/landing/): the edit loop for the page's text, with `python3 -m http.server -d
# playground/web`.
landing:
    node playground/landing/build.mjs

# The site as it ships: `playground`, then the engine's brotli-11 copy api.js serves in its place
# (playground/brotli.mjs; about 30 s).
playground-site: playground
    node playground/brotli.mjs playground/web/play/weir_playground.wasm

playground-serve: playground
    python3 -m http.server -d playground/web 8000

playground-dev: playground-site
    cd playground && npx wrangler@4 d1 migrations apply weir-shares --local && npx wrangler@4 dev --port 8000

# The wasm engine prints what the CLI prints over examples/, playground/landing/ and tests/surface/.
playground-smoke: playground
    cargo build -q --release
    node playground/smoke.mjs

# The page's state without a page or the wasm engine (playground/state.test.mjs): answers that
# arrive after an edit, and the worker's engine across traps and failed fetches; share names
# (playground/share.test.mjs); the `weir doc` reference's search ranking (src/doc/search.js,
# playground/doc-search.test.mjs); and the landing page's build (playground/landing.test.mjs).
playground-test:
    node --test playground/

# Upload playground/web/ and the share Worker to Cloudflare (playground/wrangler.jsonc) at
# https://weir-lang.org, after applying the share database's new migrations; the first run asks
# to log in. It builds the working tree, uncommitted changes included: run it in a clean
# `git worktree add --detach` of the commit to ship, after `just playground-smoke` there.
# A D1 query made in the same wrangler process that renewed the expired OAuth token (it lasts an
# hour) fails with code 7403, so `whoami` renews it in its own process first. The last line is
# the engine as a browser gets it: `br` and about 1.9 MB means api.js's brotli copy went out;
# `zstd` or `gzip` means Cloudflare re-encoded it (2.6 MB or more).
playground-deploy: playground-site
    cd playground && npx wrangler@4 whoami > /dev/null && npx wrangler@4 d1 migrations apply weir-shares --remote && npx wrangler@4 deploy
    curl -sS -o /dev/null -H 'Accept-Encoding: gzip, deflate, br, zstd' -w 'engine as a browser gets it: %{content_type}, %header{content-encoding}, %{size_download} bytes\n' https://weir-lang.org/play/weir_playground.wasm

# The tree-sitter grammar (editors/tree-sitter-weir/): regenerate its parser, run its corpus,
# then parse every tracked `.weir` file (spikes/ and `//~ ERROR S-Parse` cases aside) and every
# program of docs/tutorial.md and docs/reference.md, failing on any ERROR or MISSING node. Needs
# the `tree-sitter` CLI and a C compiler.
tree-sitter:
    python3 scripts/tree_sitter.py
