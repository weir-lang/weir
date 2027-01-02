# Developer entry points; docs/commands.md explains each. Three tiers (docs/process.md §8):
# `quick` while editing, `check` before a merge batch lands, `deep` off the critical path, on
# master in the background (`just background`); no landing waits for it.

# The per-user cache the suites' processes use (`XDG_CACHE_HOME`): the tree's own, so a gate
# neither reads nor fills the user's (kept checks, runtime objects; docs/commands.md).
test_cache := justfile_directory() / "target" / "test-cache"

# Which `weir` `quick` and `rebless` work by: `rust`, the crate of src/, or `self`, the one that is
# written in Weir (target/selfhost/weir, which `just bootstrap` makes), with no cargo and no clang.
# `just by=self quick`, or `WEIR_BY=self` for a shell; scripts/by_self.sh names what it leaves out.
by := env("WEIR_BY", "rust")
export WEIR_BY := by

# The suites that hold what selfhost/ writes in Weir to the Rust it mirrors (Cargo.toml's
# `test = false`): `just background` runs them whole, a landing that changes selfhost/ a sample.
selfhost_suites := "selfhost selfhost_fmt selfhost_elab selfhost_native selfhost_check selfhost_run selfhost_x86 selfhost_rt selfhost_wasm selfhost_programs selfhost_lines selfhost_tool"

# Tier 1, the edit loop: the corpus, spec, examples, CLI, formatter, law tests, a 600-program
# generator sweep, a 1000-mutant fuzzer smoke, the harness lint and its line budget's test
# (scripts/harness_test.sh) and its guarantees check's (scripts/guarantees_test.sh, seconds), the landing recipe's test (scripts/land_test.sh, seconds), the background job's (scripts/background_test.sh, seconds), `linearize`'s (scripts/linearize_test.sh, a second),
# scripts/metrics.py's (scripts/metrics_test.sh, a second) and `weir-mutants`' refusal of a tmpfs
# `TMPDIR` (scripts/weir_mutants_test.sh, a second), the hand-off gate's
# (scripts/handoff_test.sh, a second), the records fold's (scripts/records_test.sh, seconds) and
# rule 30's refusal of an incremental optimized build (build.rs; scripts/rule30_test.sh, seconds), the benches'
# `perf stat` reading on a hybrid CPU's output (scripts/perf_counted_test.sh, a second), the bootstrap's choice of a first `weir` (scripts/bootstrap_test.sh, a second), what a landing clears away (scripts/landed_test.sh, seconds), in the `gate` profile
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
    [ "{{by}}" != self ] || exec scripts/by_self.sh quick {{pats}}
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
        suites=(lib corpus surface spec examples cli cases fmt generate mutate std_base std_demand)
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
        for s in corpus surface spec examples cli cases fmt generate mutate std_demand; do run $s nice -n 5; show $s; done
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
        scripts/background_test.sh
        scripts/linearize_test.sh
        scripts/metrics_test.sh
        scripts/weir_mutants_test.sh
        scripts/handoff_test.sh
        scripts/records_test.sh
        scripts/rule30_test.sh
        scripts/perf_counted_test.sh
        scripts/bootstrap_test.sh
        scripts/selfhost_tool_test.sh
        scripts/landed_test.sh
        # A format error refuses the branch's `just land`; the branch sees it here first.
        cargo fmt --check
        exit $status
    fi

# What reads the text and runs nothing: the layout of the Rust and the Weir sources, clippy, and the doc
# harness (`just harness lint`).
lint:
    #!/usr/bin/env bash
    set -euo pipefail
    [ "{{by}}" != self ] || exec scripts/by_self.sh lint
    cargo fmt --check
    cargo clippy --all-targets -- -D warnings
    just harness lint

# The route matrices `land` (when the merge changes src/check/) and `handoff <base>` run
# (decisions 8260, 8269, 8462, 10056).
check_matrices := "depth handle-copy state-handle op-result op-result-field loan-lent loan-hunt loan-handle-field holder-write entry-identity entry-hunt entry-child entry-exit product"

# A stream's hand-off gate from one command (docs/agent/rules.md 38, 46): format, lints, every
# test binary, `quick`, and, given the stream's base, the model build, the route matrices and the
# playground check when what they read changed since it; no mutation pass (`just background`'s).
# Every step runs whatever an earlier one found; the first line names the commit gated, the last
# the result and the failed steps. Logs: target/handoff/<step>.log.
handoff base="":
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
        echo "handoff: no base given, so no model build, no matrices and no playground check: a branch that changes src/ or model/ owes \`just handoff <base>\`"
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
    if [ -z "{{base}}" ]; then
        :
    elif git diff --quiet "{{base}}" -- playground; then
        echo "handoff: playground/ unchanged since {{base}}, no playground check"
    else
        step playground node --test playground/
    fi
    if [ ${#failed[@]} = 0 ]; then echo "handoff: ok"; else echo "handoff: FAILED (${failed[*]})" >&2; exit 1; fi

# Tier 2, before every commit (docs/process.md): no merge markers, the harness lint and its line
# budget's test, the guarantees check's test, the landing recipe's and the background job's tests, scripts/metrics.py's and `weir-mutants`' tmpfs
# refusal's, rule 30's build refusal's (scripts/rule30_test.sh), the benches' `perf stat` reading's (scripts/perf_counted_test.sh), the bootstrap's choice of a first `weir` (scripts/bootstrap_test.sh), what a landing clears away (scripts/landed_test.sh), rules 19's and 33's checks at the call (`rule19-test`), the playground's page-state tests (node), format, lints, every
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
    scripts/background_test.sh
    scripts/metrics_test.sh
    scripts/weir_mutants_test.sh
    scripts/handoff_test.sh
    scripts/records_test.sh
    scripts/rule30_test.sh
    scripts/perf_counted_test.sh
    scripts/bootstrap_test.sh
    scripts/selfhost_tool_test.sh
    scripts/landed_test.sh
    just rule19-test
    just playground-test
    cargo fmt --check
    cargo clippy --all-targets -- -D warnings
    # The targets `--all-targets` leaves out: Cargo.toml's `test = false`.
    cargo clippy $(printf -- '--test %s ' {{selfhost_suites}}) --test mutate -- -D warnings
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
# (`model-matrices-diff`) when the merge changes the model or a matrix, the
# route matrices the merge adds or changes (and the loan, entry and product ones when src/check/ changed),
# and the test binaries but scripts/land_dispatch.sh's `later` when src/, std/ or tests/ changed (the
# native suite at -O0, over every program when the merge changes what they run on, else those it
# changes and a tenth of the rest: `WEIR_NATIVE_SINCE`, tests/native.rs `Landing`). A blessing that moves a file fails the
# landing: the branch merges master and blesses in its own worktree, where the moved interface is
# reviewed. Only a merge that passes every step is fast-forwarded onto the checkout. No mutation
# pass and no fuzzer runs here: they are `just background`'s, on master, and never block a landing.
# A step starts once what it reads is written, not once the step before it ended (decision 10610):
# after the format and the lint, the release build; after the build, the blessing beside the
# model's steps; after the blessing (its moved files read first), every other step, each test
# binary on its own (decision 10611). The cpus are the caller's affinity mask (decision 10613),
# and no step's tests share theirs: each test binary, matrix run and `model-matrices-diff`
# holds cpus of its own, as scripts/land_sched.py plans (decision 12350); the
# builds and the model's steps share the cpus no step holds.
# What passed is recorded with the git tree it passed on, the blessing's moves in it, and a later
# landing whose tree differs from that one only in what scripts/land_reads.py says few suites read
# keeps it, a line each (`land: <step> kept from <tree>`): a landing refused by one suite, mended
# there, runs that suite again and not the rest (decision 16345). Generated text (counts, case
# lists, checked facts) is computed on the merge and joins it (scripts/land_generated.py, 16346).
# After it the branches and worktrees of what has landed go, once left alone for a day (`landed`).
land branch: _host-room
    #!/usr/bin/env bash
    set -uo pipefail
    # What a build or a run reads of its caller's: an export left in a shell failed seven cases at
    # the end of a landing (a commit's name in `weir --version`).
    unset WEIR_COMMIT WEIR_ROOT WEIR_RT WEIR_DEVICE WEIR_CPU
    # An edit given a relative path from another worktree lands here (rule 19); merge only a clean tree.
    git diff --quiet && git diff --cached --quiet || { echo "land: the checkout has uncommitted changes (an edit meant for another worktree? rule 19); commit or move them first" >&2; git status --short --untracked-files=no >&2; exit 1; }
    ! git merge-base --is-ancestor "{{branch}}" HEAD 2>/dev/null || { echo "land: nothing to land: the checkout holds every commit of {{branch}}" >&2; exit 1; }
    # Gating in a scratch worktree, not `merge --no-commit` here: a kill at any point leaves the
    # checkout at its commit and clean, the half-gated merge only in the landing tree (decision 7600).
    common=$(cd "$(git rev-parse --git-common-dir)" && pwd)
    top=$(git rev-parse --show-toplevel)
    tree="${common%/.git}-landing" logs="${common%/.git}-landing/target/land"
    state="$common/weir-land.state"
    # The lock's descriptor passes to every step, so a step that outlived a killed landing holds it.
    exec 9>"$common/weir-land.lock"
    flock -n 9 || { echo "land: another landing holds $common/weir-land.lock (\`fuser -v\` on it names its processes); land once it ends" >&2; exit 1; }
    # What else runs in this repository's worktrees gives way until this shell ends, so that no
    # suite of the landing misses a deadline by it (scripts/land_aside.py, decision 17065).
    if [ "${WEIR_LAND_ASIDE:-yes}" != no ]; then
        (cd "$top" && exec 9>&- && exec setsid python3 "{{justfile_directory()}}/scripts/land_aside.py" hold $$) &
        disown
    fi
    # The cpus and the jobs: started, reaped, handed cpus (`running` holds them by process group).
    source "{{justfile_directory()}}/scripts/land_dispatch.sh"
    if [ -s "$state" ]; then
        read -r pb ps <"$state"
        echo "land: the landing of $pb onto ${ps:0:8} was interrupted before its merge reached the checkout; nothing of it was committed here, and its landing tree is reset now" >&2
    fi
    start=$(git rev-parse HEAD) cur=$(git symbolic-ref --short -q HEAD || true)
    interrupted() {
        # With `jobs -p`, a step forked as the signal came, before `running` names it.
        local p g=("${!running[@]}" $(jobs -p))
        halt "${g[@]}"
        # A process that finishes its work on SIGTERM (`weir explore` stops between two paths)
        # holds the lock until it ends: ten seconds for every step's group to empty, then SIGKILL,
        # so the next landing can start once this one has exited.
        for _ in $(seq 100); do pgrep -g "$(IFS=,; echo "${g[*]}")" >/dev/null || break; sleep 0.1; done
        for p in "${g[@]}"; do kill -KILL -- "-$p" 2>/dev/null; done
        [ ${#strays[@]} = 0 ] || kill -KILL "${strays[@]}" 2>/dev/null
        echo "land: interrupted; the checkout stays at ${start:0:8}, {{branch}} is not merged into it" >&8
        exit 143
    }
    # The trap can run inside a command whose stderr is redirected; its line goes to this one.
    exec 8>&2
    trap interrupted TERM INT
    echo "{{branch}} $start" >"$state"
    # The landing tree: made once (its target/ and model/.lake then serve every landing), reset here.
    if [ -e "$tree" ]; then
        [ "$(cd "$(git -C "$tree" rev-parse --git-common-dir 2>/dev/null || echo /nonexistent)" 2>/dev/null && pwd)" = "$common" ] || { rm -f "$state"; echo "land: $tree is not this repository's landing tree; move it away" >&2; exit 1; }
        git -C "$tree" reset -q --hard && git -C "$tree" clean -fdq || { rm -f "$state"; echo "land: cannot reset the landing tree $tree" >&2; exit 1; }
    else
        git worktree prune && git worktree add -q --detach "$tree" "$start" || { rm -f "$state"; echo "land: cannot create the landing tree $tree" >&2; exit 1; }
    fi
    [ -e "$tree/model/.lake" ] || [ ! -d "$top/model/.lake" ] || cp -a --reflink=auto "$top/model/.lake" "$tree/model/"
    rm -rf "$logs" && mkdir -p "$logs/cpu"
    msg="Merge branch '{{branch}}'"
    case $cur in master|main|"") ;; *) msg="$msg into $cur" ;; esac
    # A conflict in generated text alone is settled, and the merge gets that text as computed: the
    # counts here, before the lint reads them, the rest from the blessing (scripts/land_generated.py).
    # A clean one is made beside the tree, whose files it then moves only where they differ from the
    # last landing's: cargo builds again what a file's new time says changed.
    clean() {
        local made
        made=$(git merge-tree --write-tree "$start" "{{branch}}" 2>>"$logs/merge.log") || return
        made=$(git commit-tree -p "$start" -p "$(git rev-parse "{{branch}}^{commit}")" -m "$msg" "$made") || return
        git -C "$tree" checkout -q --detach "$made"
    }
    clean || { git -C "$tree" checkout -q --detach "$start" && git -C "$tree" merge -q --no-ff -m "$msg" "{{branch}}" >"$logs/merge.log" 2>&1; } || {
        python3 "{{justfile_directory()}}/scripts/land_generated.py" resolve "$tree" >>"$logs/merge.log" 2>&1 && git -C "$tree" commit -q --no-verify -m "$msg" >>"$logs/merge.log" 2>&1
    } || { git -C "$tree" merge --abort 2>/dev/null; rm -f "$state"; echo "land: {{branch}} does not merge cleanly here; merge master into the branch in its own worktree, gate it there, then land" >&2; exit 1; }
    # `settle`: what the generated files moved by becomes part of the merge, `m`.
    settle() {
        local wrote
        wrote=$(python3 "{{justfile_directory()}}/scripts/land_generated.py" settle "$tree") || return
        if [ -n "$wrote" ]; then
            git -C "$tree" commit -q --amend --no-edit --no-verify || return
            echo "land: the merge holds what was generated on it:" $wrote
        fi
        m=$(git -C "$tree" rev-parse HEAD)
    }
    # What it finds besides stale counts is the lint's to report.
    [ ! -f "$tree/scripts/guarantees.py" ] || (cd "$tree" && python3 scripts/guarantees.py --write >"$logs/counts.log" 2>&1)
    settle
    # What an earlier landing's verdicts are kept by (scripts/land_reads.py): the tree a step reads,
    # the merge's before the blessing and `gated` after it, moved files and all.
    verdicts="$common/weir-land-verdicts" merged=$(git -C "$tree" rev-parse 'HEAD^{tree}') gated=""
    reads() { local c=$1; shift; python3 "{{justfile_directory()}}/scripts/land_reads.py" "$c" "$@"; }
    vkey=$(reads key "{{justfile_directory()}}")
    declare -A kept=()
    # `keeps <tree> <id>…`: `kept[<id>]` is the tree that step passed on, for those a tree so near keeps.
    keeps() {
        local t=$1 id from; shift
        while read -r id from; do kept[$id]=$from; done < <(for id; do printf '%s\t%s\n' "$id" "${what[$id]:-}"; done | reads keep "$tree" "$verdicts" "$vkey" "$t")
    }
    # `skip <id>`: whether step <id> is kept, which ends it as passed and says so.
    skip() { [ -n "${kept[$1]:-}" ] || return 1; rc[$1]=0; echo "land: ${what[$1]:-${1#t:}} kept from ${kept[$1]:0:12}"; }
    # `verdict <tree> <id>`: records how step <id> ended.
    verdict() { reads put "$verdicts" "$vkey" "$1" "$2" "${what[$2]:-}" "${rc[$2]}"; }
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
    plan reads "python3 scripts/land_reads.py check"
    plan bless "the blessing (just rebless)"
    # The page's own tests; its engine is selfhost/'s, which no landing builds.
    ! changed playground || plan play "node --test playground/"
    # What a user's compiler and the macOS build make of the crate: the pinned nightly's borrow
    # checker takes code that stable's refuses (master went out so on 26 December).
    ! changed src tests build.rs Cargo.toml Cargo.lock || plan stable "just stable"
    # The proofs on the merge (rule 29): two proof branches each built alone merge unbuilt, and
    # model-diff builds only `kw` (round r8100: a 137 s landing; `just model` after took 634 s).
    # model/inside.txt is the pin model-diff itself judges and writes, no source of the proofs.
    model=(model ':!model/inside.txt')
    ! changed "${model[@]}" || plan model "just model"
    # A branch's cases entering the model's fragment move model/inside.txt; a disagreement fails here.
    plan mdiff "MODEL_DIFF_PIN=1 just model-diff"
    # `kw` against weir over the route matrices' programs inside Kernel W (decision 8160), on the
    # proofs' and model-diff's builds: a merge moving the model, the checker or a matrix makes a
    # row of model/matrix-disagreements.txt stale or a new one appear (round r8100: stale three
    # times between `deep`s). Whole when the model or the matrices' driver changed (586 s wall,
    # 5,187 CPU-s on 10 hyperthreads at 7c2bb87c9, 232,401 programs, weir and `kw` built); over
    # the matrices whose directory the merge adds or changes when only they do. A merge that
    # moves the checker alone leaves it to `just background`, which runs it whole (decision 16341).
    mmd=$(echo $dirs)
    if changed "${model[@]}" scripts/matrices.py; then mmd=""; plan mmd "just model-matrices-diff"
    elif [ -n "$mmd" ]; then plan mmd "just model-matrices-diff $mmd"; fi
    # The route matrices on this build: every one whose directory the merge adds or changes,
    # and the loan, entry and product matrices when the checker changed (609 CPU-s at the base,
    # and the product's 831 more at 68f713bf0, cold on 4 cpus, with its widened values,
    # decisions 8260, 8269, 8462).
    mats=$(echo $dirs); ! changed src/check || mats=$(echo {{check_matrices}} $dirs)
    [ -z "$mats" ] || plan mats "just matrices $mats"
    # Every suite, not the ones a stream chose to run: a landing that skips one lands what only
    # `--test metamorphic` or another unrun binary sees (decision 7327).
    ! changed src std tests selfhost || plan tests "cargo test --profile gate --no-fail-fast"
    # Those of selfhost/, which `cargo test` leaves out, where the merge moves what they judge: a
    # change of the Rust side alone that selfhost/ does not mirror yet is no landing's failure, but
    # where the two say apart of a case what tests/selfhost_tool.d/known does not hold.
    selfhost=""; ! changed src/check src/surface std examples tests/corpus tests/surface tests/std tests/cli/query.weir || selfhost="--test selfhost_lines "
    ! changed selfhost 'tests/selfhost*' tests/lsp-sessions playground || selfhost="$(printf -- '--test %s ' {{selfhost_suites}})"
    # Two faults of a std module's lowering on demand landed while no landing ran its cases
    # (decision 16407): one that moves a module runs those naming it (`WEIR_STD_DEMAND_SINCE`).
    ! changed 'std/*.weir' || later=${later/ std_demand / }

    # What each job that holds cpus spent at the last landing, kept beside the lock so a new
    # landing tree plans with the old one's; the binaries' share is planned before they are built.
    costs=$common/weir-land-costs
    costs_read "$costs"
    # What tests/native.rs runs whole for (`RUNS_ON`).
    ! changed src/native src/layout.rs 'src/interp*' 'src/prelude*' || whole t:native
    suites_cost() {
        local k; tcost=0
        for k in "${!cost[@]}"; do
            case $k in *+) continue ;; t:selfhost*) case " $selfhost" in *" ${k#t:} "*) ;; *) continue ;; esac ;; t:*) ;; *) continue ;; esac
            case $later in *" ${k#t:} "*) continue ;; esac
            [ -n "${kept[$k]:-}" ] || tcost=$((tcost + ${cost[$k]:-0}))
        done
    }
    suites_cost

    # `start <id> <cpus>`: step <id>, or test binary `t:<name>`, in the landing tree on those cpus,
    # in its own process group, its output in target/land/<n>.log (a binary's in <n>/<name>.log).
    cap=$logs/${num[tests]:-0} tlog=$logs/${num[tests]:-0}.log
    start() {
        local id=$1 cpus=$2 log=$logs/${num[$1]:-}.log
        case $id in
            fmt) set -- cargo fmt --check ;;
            lint) set -- python3 scripts/harness.py lint ;;
            build) set -- env RUSTC_WRAPPER= cargo build -q --release ;;
            # The test binaries, beside the release build (each profile has its own lock) and not
            # after the blessing: the first suite started 18 minutes into a landing. The blessing
            # and the test step find them made; what fails to compile is theirs to tell. Then the
            # self-hosted compiler and what it builds, which a dozen suites waited four minutes for.
            warm) log=$logs/warm.log; set -- env RUSTC_WRAPPER= CARGO_INCREMENTAL=0 SELFHOST_SUITES="$selfhost" bash -c 'cargo test -q --profile gate --no-run; [ -z "$SELFHOST_SUITES" ] || { cargo test -q --profile gate --no-run $SELFHOST_SUITES && cargo test -q --profile gate --test selfhost_run -- --ignored makes_what_the_suites_run; }' ;;
            reads) set -- python3 scripts/land_reads.py check ;;
            # The model's pin is `mdiff`'s, beside it.
            bless) set -- env XDG_CACHE_HOME="$tree/target/test-cache" just rebless --but-model ;;
            play) set -- node --test playground/ ;;
            stable) set -- env RUSTC_WRAPPER= CARGO_TARGET_DIR="$tree/target/stable" just stable ;;
            model) set -- just model target/proofs/model ;;
            mdiff) set -- env MODEL_DIFF_PIN=1 just model-diff ;;
            # A worker for each of the landing's cpus, whatever it holds at first: it is given the rest as they free.
            mmd) set -- env MODEL_MATRICES_JOBS="$widest" just model-matrices-diff $mmd ;;
            mats) set -- env -u WEIR just matrices $mats ;;
            # Builds the binaries and records how cargo runs each (the runner), running none.
            tests) set -- env RUSTC_WRAPPER= CARGO_INCREMENTAL=0 XDG_CACHE_HOME="$tree/target/test-cache" WEIR_NATIVE_SINCE="$start" WEIR_STD_DEMAND_SINCE="$start" WEIR_LAND_CAPTURE="$cap/run" SELFHOST_SUITES="$selfhost" bash -c 'cargo test -q --profile gate --no-fail-fast "$@" && { [ -z "$SELFHOST_SUITES" ] || cargo test -q --profile gate --no-fail-fast $SELFHOST_SUITES "$@"; }' tests --config "target.$host.runner = ['$logs/runner']" ;;
            t:*) start_bin "$id" "$cpus"; return ;;
        esac
        launch "$id" "$cpus" "$tree" "$log" "$@"
    }
    # The jobs that hold cpus, as `plan` decides (`pending`: the binaries' cost while they are
    # built).
    dispatch() {
        pending=0
        [ -z "${num[tests]:-}" ] || [ -n "${rc[tests]+x}" ] || pending=$tcost
        hand_out
    }
    # A step still running or queued.
    gating() { [ ${#queue[@]} != 0 ] || [ ${#running[@]} != 0 ]; }
    fail=() queue=() tfail=() tleft=0
    # `failed <key> <text>`: a failure, listed in its key's order (a step's number, tenfold).
    failed() { fail+=("$(printf '%05d' "$1") $2"); }
    judged() { [ "${rc[$ended]}" = 0 ] || failed $((num[$ended] * 10)) "${what[$ended]} (exit ${rc[$ended]}; log $logs/${num[$ended]}.log)"; }
    # What the blessing or the re-pin moved: `moved_fails <files>`.
    moved_fails() { failed $((num[mdiff] * 10 + 5)) "the blessing or the model's pin moved files (a branch blessed against an older master; merge master and \`just rebless\` in its worktree): $(echo $1)"; }
    # The test step's end, once its last binary's: failed if its build or any binary did.
    tested() {
        local r=${rc[tests]}
        [ -z "${told:-}" ] || return 0
        told=1
        [ "$r" != 0 ] || [ ${#tfail[@]} = 0 ] || r=101
        [ "$r" = 0 ] || failed $((num[tests] * 10)) "${what[tests]} (exit $r; log $logs/${num[tests]}.log${tfail[*]:+; failed: ${tfail[*]}})"
    }

    # The seconds-long checks first; a failure there stops before the build.
    for id in fmt lint reads; do start "$id" "$all"; reap; judged; done
    if [ ${#fail[@]} = 0 ]; then
        keeps "$merged" bless ${num[model]:+model} mdiff ${num[mmd]:+mmd}
        # The proofs of a joined model no tree proved are the landing's longest chain, one module
        # after another (landing 18 ended 83 minutes after every other step), so they start first,
        # and in a copy of the merge's model/, since two `lake` builds in one directory race and
        # model-diff's would wait. What any checkout proved comes out of lake's cache
        # (model/lakefile.toml; decision 16408).
        if [ -n "${num[model]:-}" ] && ! skip model; then
            rm -rf "$tree/target/proofs" && mkdir -p "$tree/target/proofs"
            git -C "$tree" archive HEAD model | tar -x -C "$tree/target/proofs"
            start model "$(loose)"
        fi
        start build "$(loose)"
        [ -z "${num[tests]:-}" ] || start warm "$(loose)"
        until [ -n "${rc[build]+x}" ]; do
            reap
            [ "$ended" != model ] || { verdict "$merged" model; judged; }
        done
        ended=build; judged
        [ "${rc[build]}" = 0 ] || halt "${!running[@]}"
    fi
    if [ "${rc[build]:-1}" = 0 ] && [ ${#fail[@]} = 0 ]; then
        if [ -n "${num[tests]:-}" ]; then
            host=$(cd "$tree" && rustc -vV | sed -n 's/^host: //p')
            mkdir -p "$cap/run"
            runner "$logs/runner"
        fi
        # What the blessing moved, read before a step that writes in the tree starts: the generated
        # files join the merge, the rest refuses it. `gated` is the tree every later step reads,
        # moved files in it, the model's pin aside: once the branch commits what moved, its merge is
        # this tree.
        blessed() {
            settle
            moved=$(git -C "$tree" status --short | grep -v '^.. model/')
            gated=$(export GIT_INDEX_FILE="$logs/index"; cd "$tree" && git read-tree HEAD && git add -A -- . ':!model' && git write-tree)
            # One that moved a file is no pass, though it exits 0.
            [ -z "$moved" ] || rc[bless]=1
            [ -n "${kept[bless]:-}" ] || verdict "$gated" bless
            keeps "$gated" ${num[play]:+play} ${num[stable]:+stable} ${num[mats]:+mats} $(reads ids "$verdicts" | grep '^t:')
            suites_cost
            if [ -n "$moved" ]; then moved_fails "$moved"; elif [ ${#fail[@]} = 0 ]; then
                [ -z "${num[play]:-}" ] || skip play || start play "$(loose)"
                [ -z "${num[stable]:-}" ] || skip stable || start stable "$(loose)"
                [ -z "${num[tests]:-}" ] || start tests "$(loose)"
                [ -z "${num[mats]:-}" ] || skip mats || queue+=(mats)
            fi
        }
        if skip bless; then blessed; else start bless "$(loose)"; fi
        # As model-diff ends, or at once where that is kept.
        after_mdiff() { [ -z "${num[mmd]:-}" ] || skip mmd || queue+=(mmd); }
        if skip mdiff; then after_mdiff; else start mdiff "$(loose)"; fi
        dispatch
        while gating; do
            reap
            # What a failure stopped has no verdict.
            [ -z "$ended" ] || [ -z "${cut[$ended]:-}" ] || { dispatch; continue; }
            # The re-pin's verdict waits for what it moved, below.
            case $ended in ""|warm|bless|tests|mdiff) ;; model|mmd) verdict "$merged" "$ended" ;; *) verdict "$gated" "$ended" ;; esac
            case $ended in
                ""|warm) ;;
                tests)
                    # Every binary cargo would have run, run as cargo would have, each on cpus of
                    # its own; the doc tests ran in the step itself.
                    queue_bins "$tree"
                    for id in "${queue[@]}"; do
                        [ "${id#t:}" != "$id" ] && skip "$id" | tee -a "$tlog" | grep . || continue
                        tleft=$((tleft - 1)) queue=($(for q in "${queue[@]}"; do [ "$q" = "$id" ] || echo "$q"; done))
                    done
                    [ "$tleft" != 0 ] || tested
                    ;;
                t:*)
                    bin_ended
                    [ "$tleft" != 0 ] || tested
                    ;;
                *) judged ;;
            esac
            case $ended in
                bless) blessed ;;
                mdiff) after_mdiff ;;
            esac
            # Once the blessing and model-diff have both ended: the pin's move, in model/, where no
            # other step writes.
            if [ -z "${checked:-}" ] && [ -n "${rc[bless]+x}" ] && [ -n "${rc[mdiff]+x}" ]; then
                checked=1
                pin=$(git -C "$tree" status --short -- model)
                [ -z "$pin" ] || moved_fails "$pin"
                # A pin that moved is no pass, though the re-pin exits 0.
                [ -z "$pin" ] || rc[mdiff]=1
                [ -n "${kept[mdiff]:-}" ] || verdict "$merged" mdiff
            fi
            # A failure ends what is long; the short suites run on, for all of theirs to be known.
            if [ -z "${stopped:-}" ] && [ $((${#fail[@]} + ${#tfail[@]})) != 0 ]; then
                stop_at_failure
                [ "$tleft" != 0 ] || [ ${#tfail[@]} = 0 ] || tested
            fi
            dispatch
        done
        # What each job that held cpus spent, its share at the next landing.
        costs_write "$costs"
    fi
    if [ ${#fail[@]} != 0 ]; then
        rm -f "$state"
        echo "land: {{branch}} is not merged: the checkout stays at ${start:0:8}; the merge gated is ${m:0:8} in $tree. Fix the branch in its own worktree (merge master into it, gate it there), then land again." >&2
        printf '%s\n' "${fail[@]}" | sort | cut -d' ' -f2- | sed 's/^/land: FAILED: /' >&2
        exit 1
    fi
    # The checkout is what it was when the gating began, or nothing lands.
    if ! { [ "$(git rev-parse HEAD)" = "$start" ] && git diff --quiet && git diff --cached --quiet && WEIR_INTEGRATOR=1 git merge -q --ff-only "$m"; }; then
        rm -f "$state"; echo "land: FAILED: the checkout moved or changed while {{branch}} was gated; it stays as it is, land again" >&2; exit 1
    fi
    rm -f "$state"
    echo "land: {{branch}} merged as ${m:0:8}"
    # The merge is of the tip the gating began from; a commit made on the branch meanwhile is not
    # in it (round r10072: a docs commit stayed out, found only when `git branch -d` refused).
    gated=$(git rev-parse "$m^2") now=$(git rev-parse "{{branch}}")
    [ "$gated" = "$now" ] || { echo "land: FAILED: {{branch}} is merged as it was when gating began (${gated:0:8}), but it moved to ${now:0:8} meanwhile; land it again for the commits after (a branch under \`just land\` takes no commits)" >&2; exit 1; }
    # What goes is no part of whether it landed.
    timeout 1800 python3 "{{justfile_directory()}}/scripts/landed.py" --clean || true
    echo "land: ok"

# What has landed and still lies about: branches, their worktrees with their `target/`, the branches of
# their runs on GitHub. Says what would go, and with `--clean` removes it, as `just land` does at its end;
# `--idle <hours>` for what was touched in the last day too. scripts/landed.py says what is never removed;
# its test scripts/landed_test.sh runs in `quick`.
landed *args:
    python3 scripts/landed.py {{args}}

# The suites' reads as they run, against the table by which a landing keeps their verdicts: every test
# binary once under strace (scripts/land_trace.py, decision 17066), or those named. A step of `background`.
land-reads *suites:
    rm -rf target/land-reads
    PYTHONPATH=scripts python3 scripts/land_trace.py run target/land-reads {{suites}}
    python3 scripts/land_trace.py check target/land-reads

# Tier 3, off the critical path (hours): what `just background` runs on master, and what a person
# may run in a worktree; no landing waits for it. `check`, every
# route matrix whole (`check` ran their samples), mutants
# on everything changed since `base`, and the long sweeps and fuzzer runs. The sweeps start
# after the seeds `check` ran (generator 0..6599, native 0..999); the fuzzers' 15 minutes are
# wall clock and reach far past `check`'s fixed set, so new findings belong here. They run on
# `seed`, fresh from /dev/urandom unless given, printed at the start and beside the fuzzer's
# result (`just deep <base> <seed>` reruns it); it reaches that step only (the sweeps are fixed
# ranges, disjoint from `check`'s). `fuzz-smoke` keeps the AFL targets building and running on
# the pinned toolchain. Its mutation step is `mutants-owed`: only what no earlier pass covered
# (decision 4573; `refs/weir/mutated`, which only `mutants-owed` moves), every mutant judged
# (`--no-defer`: a pass defers nothing to a next one). `flags` go to it: `just deep <base> <seed>
# "" --iterate` resumes a stopped round gate without retesting what it caught.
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
    just -q _deep-steps "" "{{base}}" "$seed" "{{jobs}}" {{flags}}

# `deep`'s steps after `check`, and `background`'s: each runs whatever an earlier one found, so one
# run reports every finding; one line a step (`deep: <name>: exit <n>, <s> s`), the failures last.
# With `logs` (a directory), each step's output goes to <logs>/<nn>.log and its name, exit status,
# seconds, log and command to a line of <logs>/steps.tsv, which `background`'s report reads.
_deep-steps logs base seed jobs="" *flags:
    #!/usr/bin/env bash
    set -uo pipefail
    logs="{{logs}}" seed="{{seed}}"
    failed=() n=0
    step() {
        local name=$1 c=0 t=$SECONDS log=""; shift
        n=$((n + 1))
        if [ -n "$logs" ]; then log=$logs/$(printf %02d "$n").log; "$@" >"$log" 2>&1 || c=$?; else "$@" || c=$?; fi
        echo "deep: $name: exit $c, $((SECONDS - t)) s${log:+ (log $log)}"
        [ -z "$logs" ] || printf '%s\t%s\t%s\t%s\t%s\n' "$name" "$c" "$((SECONDS - t))" "$log" "$*" >>"$logs/steps.tsv"
        [ "$c" = 0 ] || { failed+=("$name (exit $c)"); echo "deep: $name failed (exit $c)" >&2; }
    }
    # Every program of every route matrix, where `check` ran list.txt's samples, on check's release
    # build, whose cached results the samples left (decision 7902): at 21e13b48c 172,686 programs,
    # 2,934 CPU-s past the samples' 268 (1,592 s on 2 hyperthreads of a loaded host).
    step "matrices (every program of tests/matrices/list.txt; a HOLE row not in known-holes.txt fails)" env WEIR= CARGO_INCREMENTAL=0 just matrices
    # The self-hosted front end against the Rust one, sampled in a landing of selfhost/ and not in `check` (Cargo.toml's
    # `test = false`): syntax it does not have yet is a finding here, each file on a DRIFT line.
    # Where a suite samples, this is the whole (`WEIR_SELFHOST_STEP`).
    for s in {{selfhost_suites}}; do
        step "$s" env WEIR_SELFHOST_STEP=1 CARGO_INCREMENTAL=0 XDG_CACHE_HOME={{test_cache}} cargo test -q --profile gate --test "$s"
    done
    # The suites check on one thread (.cargo/config.toml): here on several, to the same verdicts.
    step "checks on 4 threads" env WEIR_CHECK_THREADS=4 CARGO_INCREMENTAL=0 XDG_CACHE_HOME={{test_cache}} cargo test -q --profile gate --test corpus --test std
    step "mutants-owed" just mutants-owed "{{base}}" "{{jobs}}" --no-defer {{flags}}
    step "self-mutants" just self-mutants "{{jobs}}"
    step "gen 100000 6600" just gen 100000 6600
    step "mutate 300 WEIR_MUT_SEED=$seed (replay: WEIR_MUT_SEED=$seed WEIR_MUT_REPLAY=<i> just mutate 300)" env WEIR_MUT_SEED=$seed just mutate 300
    step "mutate-carriers 300 WEIR_MUT_SEED=$seed (replay: WEIR_MUT_SEED=$seed WEIR_MUT_REPLAY=<i> just mutate-carriers)" env WEIR_MUT_SEED=$seed just mutate-carriers 300
    step "broken-loans" just broken-loans --seed "$((seed % 1000000007))"
    step "self-fuzz 300" just self-fuzz 300 --first $((seed % 1000000007 * 4096))
    step "fuzz-smoke" just fuzz-smoke
    step "playground-smoke" just playground-smoke
    # A lost wake of the native schedulers, by pauses at every lock and step of a nap.
    step "rt-jitter" just rt-jitter 24
    # What `just land` keeps a verdict by (scripts/land_reads.py), held to what the suites open.
    step "land-reads" just land-reads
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

# The background job: mutation testing and the long sweeps and fuzzers, off every landing's path.
# In `<repository>-background`, a worktree beside the checkout made once and reset at each run to
# master's commit, detached, at idle priority (nice 19, `ionice -c 3` where it works, a user
# systemd scope capped at three quarters of the memory where a user manager answers), it runs
# `deep`'s steps from `refs/weir/mutated`: `check`, then every other step of `deep` whatever
# `check` found. It writes one report outside every worktree, `<git common dir>/weir-background/
# <commit>.md` (`last.md` links to the last), its logs beside it in `<commit>/`: the commit, the
# base, the seed, each step's exit status and wall time, every mutation survivor by name, every
# finding with its replay, every file on which what selfhost/ writes in Weir drifted from the Rust
# it mirrors (tests/selfhost*.rs). It exits 0 once it ran to its end whatever it found (findings are
# the report's), 1 when it cannot run: `refs/weir/mutated` unset, a tree it cannot make or reset,
# another run holding its lock (`weir-background/lock`, not the landing's: neither waits for the
# other). Its `mutants-owed` moves the ref to the commit it covered once its pass ran to its end,
# survivors or not. `TMPDIR` unset or on tmpfs: `<repo>-background-tmp`, since a case asks for a
# directory in no repository.
# Detached, from the checkout: `systemd-run --user --unit=weir-background --collect --same-dir -E PATH="$PATH" just background`.
background jobs="": _host-room
    #!/usr/bin/env bash
    set -uo pipefail
    trap 'exit 143' TERM; trap 'exit 130' INT
    common=$(cd "$(git rev-parse --git-common-dir)" && pwd)
    tree="${common%/.git}-background" dir="$common/weir-background"
    mkdir -p "$dir"
    exec 9>"$dir/lock"
    flock -n 9 || { echo "background: another run holds $dir/lock (\`fuser -v\` on it names its processes)" >&2; exit 1; }
    from=$(git rev-parse -q --verify refs/weir/mutated) || { echo "background: refs/weir/mutated is unset, so no pass has a base; set it to the last commit a pass covered (\`git update-ref refs/weir/mutated <commit>\`), then run again" >&2; exit 1; }
    head=$(git rev-parse -q --verify refs/heads/master || git rev-parse -q --verify refs/heads/main) || { echo "background: no master or main branch to run on" >&2; exit 1; }
    short=$(git rev-parse --short=9 "$head")
    if [ -e "$tree" ]; then
        [ "$(cd "$(git -C "$tree" rev-parse --git-common-dir 2>/dev/null || echo /nonexistent)" 2>/dev/null && pwd)" = "$common" ] || { echo "background: $tree is not this repository's background tree; move it away" >&2; exit 1; }
        git -C "$tree" reset -q --hard && git -C "$tree" clean -fdq && git -C "$tree" checkout -q --detach "$head" || { echo "background: cannot reset the background tree $tree" >&2; exit 1; }
    else
        git worktree prune && git worktree add -q --detach "$tree" "$head" || { echo "background: cannot create the background tree $tree" >&2; exit 1; }
    fi
    [ -e "$tree/model/.lake" ] || [ ! -d "${common%/.git}/model/.lake" ] || cp -a --reflink=auto "${common%/.git}/model/.lake" "$tree/model/"
    if [ -z "${TMPDIR:-}" ] || [ "$(stat -f -c %T "$TMPDIR" 2>/dev/null)" = tmpfs ]; then export TMPDIR=$tree-tmp; fi
    mkdir -p "$TMPDIR"
    run=(nice -n 19)
    ! ionice -c 3 true 2>/dev/null || run+=(ionice -c 3)
    if systemd-run --user --scope -q -p MemoryMax=64M -- true 2>/dev/null; then
        run=(systemd-run --user --scope -q -p MemoryMax=$(awk '/^MemTotal:/ { print $2 * 768 }' /proc/meminfo) -p MemorySwapMax=0 -- "${run[@]}")
    fi
    seed=$(od -An -N4 -tu4 /dev/urandom | tr -d ' ')
    logs=$dir/$short began=$(date -Is)
    rm -rf "$logs" && mkdir -p "$logs"
    echo "background: ${short} (master) from ${from:0:9}, seed $seed, in $tree; logs $logs"
    t=$SECONDS c=0
    (cd "$tree" && exec "${run[@]}" just check) >"$logs/00.log" 2>&1 || c=$?
    echo "background: check: exit $c, $((SECONDS - t)) s (log $logs/00.log)"
    printf '%s\t%s\t%s\t%s\t%s\n' check "$c" "$((SECONDS - t))" "$logs/00.log" "just check" >"$logs/steps.tsv"
    (cd "$tree" && exec "${run[@]}" just -q _deep-steps "$logs" "$from" "$seed" "{{jobs}}")
    # The report, written whole, then linked as the last.
    now=$(git rev-parse -q --verify refs/weir/mutated)
    owed=$tree/mutants.land/${from:0:8}-${head:0:8}.txt
    selves=$tree/mutants.land/self-$(git rev-parse --short=8 "$head").txt
    {
        echo "# Background run at $short"
        echo
        echo "- commit: $head (master)"
        echo "- base: $from (\`refs/weir/mutated\` at the start)"
        echo "- seed: $seed (\`just deep $from $seed\` in a worktree at the commit reruns the sweeps)"
        echo "- began $began, ended $(date -Is)"
        if [ "$now" = "$head" ]; then echo "- \`refs/weir/mutated\`: moved to $short"; else echo "- \`refs/weir/mutated\`: stays at ${now:0:9} (the pass did not run to its end; see its log)"; fi
        echo
        echo "## Steps"
        echo
        echo "| step | exit | wall s | log |"
        echo "|---|---|---|---|"
        while IFS=$'\t' read -r name c secs log _; do echo "| $name | $c | $secs | $log |"; done <"$logs/steps.tsv"
        echo
        # How near each checker is to no holes, to compare days by: mutants, findings, their classes.
        while IFS=$'\t' read -r name _ _ log _; do sed -n "s/^carriers: /- ${name%% *}: &/p" "$log"; done <"$logs/steps.tsv"
        echo
        echo "## Mutation survivors"
        echo
        if [ "$now" != "$head" ]; then
            # A pass that stopped before judging (a stale exclusion, a failing baseline) tested
            # nothing: "none." here hid two such runs (round r14976).
            IFS=$'\t' read -r oc olog < <(awk -F'\t' '$1 == "mutants-owed" { print $2 "\t" $4 }' "$logs/steps.tsv") || true
            echo "not judged: \`mutants-owed\` exited ${oc:-?} before its pass ended, so this run tested no mutant (log ${olog:-?}):"
            [ ! -f "${olog:-}" ] || grep -E '^(weir-mutants|mutants-owed): |^  entry ' "$olog" | head -n 10 | sed 's/^/    /'
        elif [ -s "$owed" ]; then sed 's/^/- /' "$owed"; else echo "none."; fi
        echo
        echo "## Mutation survivors of the checker written in Weir"
        echo
        # The first pass of all knows no survivor and lists thousands: the report names a few.
        IFS=$'\t' read -r sc slog < <(awk -F'\t' '$1 == "self-mutants" { print $2 "\t" $4 }' "$logs/steps.tsv") || true
        case ${sc:-} in
            0) echo "none that an earlier pass did not know." ;;
            1) head -n 200 "$selves" | sed 's/^/- /'
               [ "$(wc -l <"$selves")" -le 200 ] || echo "- and $(($(wc -l <"$selves") - 200)) more in $selves" ;;
            *) echo "not judged: \`self-mutants\` exited ${sc:-?} before its pass ended (log ${slog:-?}):"
               [ ! -f "${slog:-}" ] || grep '^self-mutants: ' "$slog" | head -n 10 | sed 's/^/    /' ;;
        esac
        echo
        echo "## Findings"
        echo
        found=0
        while IFS=$'\t' read -r name c secs log cmd; do
            [ "$c" != 0 ] && [ "$name" != mutants-owed ] && [ "$name" != self-mutants ] || continue
            found=1
            case $name in
                check) mseed=1 again=mutate-set ;;
                mutate-carriers*) mseed=$seed again=mutate-carriers ;;
                mutate*) mseed=$seed again="mutate 300" ;;
                *) mseed="" ;;
            esac
            if [ -n "$mseed" ] && grep -q '^FINDING ' "$log"; then
                grep '^FINDING ' "$log" | while IFS= read -r l; do
                    i=$(sed -n 's/.*: mutant \([0-9]*\) .*/\1/p' <<<"$l")
                    echo "- $name: \`$l\`; replay: \`WEIR_MUT_SEED=$mseed WEIR_MUT_REPLAY=$i just $again\`"
                done
            elif grep -q '^DRIFT ' "$log"; then
                echo "- $name (exit $c): $(grep -c '^DRIFT ' "$log") files on which selfhost/ and the Rust implementation differ; replay: \`$cmd\` in a worktree at $short; log $log"
                sed -n 's/^DRIFT /    /p' "$log"
            else
                echo "- $name (exit $c): replay: \`$cmd\` in a worktree at $short; log $log"
                grep -E '^FINDING |^// [0-9]+: |HOLE|FAILED|panicked' "$log" | head -n 100 | sed 's/^/    /'
            fi
        done <"$logs/steps.tsv"
        [ "$found" = 1 ] || echo "none."
        echo
        echo "## Logs"
        echo
        echo "- $logs (each step's \`<nn>.log\`; \`steps.tsv\`)"
        [ ! -s "$owed" ] || echo "- $owed (the pass's survivors as \`mutants-owed\` listed them)"
        [ ! -s "$selves" ] || echo "- $selves (those of the checker written in Weir)"
    } >"$dir/$short.md.new" && mv "$dir/$short.md.new" "$dir/$short.md" && ln -sfn "$short.md" "$dir/last.md" || { echo "background: cannot write the report $dir/$short.md" >&2; exit 1; }
    echo "background: report $dir/$short.md"

# The last background run's report, or a line saying no run has ended (exit 1).
background-report:
    #!/usr/bin/env bash
    f=$(cd "$(git rev-parse --git-common-dir)" && pwd)/weir-background/last.md
    [ -e "$f" ] || { echo "background: no run has ended ($f does not exist)" >&2; exit 1; }
    cat "$f"

# The crate builds on stable: nightly (rust-toolchain.toml) is only for the mutants runs' libtest
# flags.
stable:
    cargo +stable check --all-targets

# Build every Lean library, proofs included (no `sorry`: process.md §4), failing on any warning
# (`--wfail`; Lake replays a cached module's warnings, so an unchanged file's still count).
model dir="model": _host-room
    cd {{dir}} && PATH="$HOME/.elan/bin:$PATH" lake build --wfail KW kw
    ! grep -rnw sorry {{dir}}/KW --include='*.lean'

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
    WEIR=$(scripts/weir.sh)
    export WEIR
    python3 scripts/matrices.py oracle {{args}}

# What a callee's `stores in` lines say against what a run finds stored (scripts/stores_said.py, decision
# 17865): callees drawn by a seed, each that is accepted run on arrays that differ and read back.
# `WEIR=<binary>` (default: this tree's release build, built first).
stores-said count="4000" seed="1":
    #!/usr/bin/env bash
    set -euo pipefail
    WEIR=$(scripts/weir.sh)
    export WEIR
    python3 scripts/stores_said.py {{count}} {{seed}}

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

# The same of the carriers alone (tests/mutator/carry.rs): a case that stops when run, a local or a
# parameter of it put in a struct, an array, a `Buf` or the like, so that a rule may miss it. The
# `carriers:` line, mutants, findings and their classes by seed and monitor, is the measure of how near
# the checker is to no holes; `self-fuzz` prints the self-hosted one's.
mutate-carriers secs="3600":
    WEIR_MUT_OPS=carry-local,carry-param,carry-code,carry-over just mutate {{secs}}

# The carriers of the checker written in Weir (selfhost/fuzz.weir), over the surface's cases; `flags`
# are the fuzzer's (`target/self-fuzz/fuzz --help`): `--first` for other programs, `--show <n>` for one.
self-fuzz secs="3600" *flags:
    #!/usr/bin/env bash
    set -euo pipefail
    weir=target/selfhost/weir
    if [ ! -x $weir ] || [ -n "$(find selfhost std -name '*.weir' -newer $weir -print -quit)" ]; then just bootstrap; fi
    export WEIR_ROOT=$PWD
    mkdir -p target/self-fuzz
    WEIR_BACKEND=own $weir build --unchecked -O selfhost/fuzz.weir -o target/self-fuzz/fuzz
    exec target/self-fuzz/fuzz --surface --carry --seconds {{secs}} {{flags}}

# A read of a borrow that a write ended, put into every function of std/ and selfhost/: both checkers tell
# each, or the function is one they do not judge. `flags` are scripts/broken_loans.py's: `--files` for some,
# `--alone <n>` for how many of a file are asked one at a time too.
broken-loans *flags:
    #!/usr/bin/env bash
    set -euo pipefail
    weir=target/selfhost/weir
    if [ ! -x $weir ] || [ -n "$(find selfhost std -name '*.weir' -newer $weir -print -quit)" ]; then just bootstrap; fi
    cargo build -q --release
    exec python3 scripts/broken_loans.py target/release/weir $weir {{flags}}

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
# Before the push it prepares: read the landed commit's background report (`just background-report`);
# its `check` runs property tests and the mutation pass no landing runs (r15304: master went out red).
[positional-arguments]
linearize *args:
    scripts/linearize.sh "$@"

# The mutation pass owed (decision 4573): every mutant src/ has that it did not have, or excluded,
# at `refs/weir/mutated`, the last commit a pass covered (shared by every worktree), or at `base`
# when that is newer or the ref unset; the ref then moves to HEAD. A mutant is what it replaces in
# its function and the line it is on, not where (`weir-mutants --since`), so moved code owes
# nothing. `deep` runs it, and so `just background` on master; no landing does, and nothing else
# moves the ref. Survivors, timeouts and deferred mutants go to mutants.land/<from>-<to>.txt and
# fail the recipe until triaged (process.md §8); a pass that did not run (weir-mutants exit 1 or 4)
# moves nothing. The driver has already rerun every timeout once at a quarter of the jobs
# (decision 9910): one listed after that rerun carries "(rerun after a timeout)"; a survivor whose
# capped target ran only its sample carries "(missed on a sample)", and a mutant left untested
# behind its function's survivor "(deferred behind a survivor of its function)".
# `jobs` is how many mutants run at once (default a quarter of the cores, each test process on
# cores/jobs threads). Flags reach the driver as given, so a `--re` regex may hold spaces.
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
    if git diff --quiet "$from" "$head" -- src mutants/exclude.toml; then
        git update-ref refs/weir/mutated "$head"
        echo "mutants-owed: nothing in src/ or mutants/exclude.toml since ${from:0:8}"
        exit 0
    fi
    # mutants.out is read below only if written after this file.
    stamp=$(mktemp)
    c=0; just weir-mutants --since "$from" ${2:+-j "$2"} "${@:3}" || c=$?
    case $c in
        0|2|3) ;;
        *) rm -f "$stamp"; echo "mutants-owed: weir-mutants exited $c; refs/weir/mutated stays at ${from:0:8}" >&2; exit "$c" ;;
    esac
    git update-ref refs/weir/mutated "$head"
    mkdir -p mutants.land
    out="mutants.land/${from:0:8}-${head:0:8}.txt"
    # A diff with no mutants writes no mutants.out: read only what this run wrote.
    : >"$out"
    if [ mutants.out/outcomes.json -nt "$stamp" ]; then
        lists=()
        for f in rerun sampled missed timeout deferred; do
            [ ! -e "mutants.out/$f.txt" ] || lists+=("mutants.out/$f.txt")
        done
        awk 'FILENAME ~ /rerun/ { r[$0] = 1; next } FILENAME ~ /sampled/ { s[$0] = 1; next }
            FILENAME ~ /deferred/ { print $0 "  (deferred behind a survivor of its function)"; next }
            { print $0 (($0 in r) ? "  (rerun after a timeout)" : "") (($0 in s) ? "  (missed on a sample)" : "") }' \
            "${lists[@]}" >"$out"
    fi
    rm -f "$stamp"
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

# The mutants of the checker written in Weir, selfhost/check/, and of the interpreter that monitors it,
# selfhost/interp/, over the corpus and what the surface's cases elaborate to (selfhost/mutants.weir,
# scripts/self_mutants.sh): those of the functions that changed since the last pass, whose results are in
# <git common dir>/weir-background/self-mutants/; every one with `--all`, or where no pass has run. Fails
# where one survives that the last pass did not know, listed in mutants.land/self-<commit>.txt. `jobs`
# processes at once, every core by default; `check` or `interp` names one of the two.
self-mutants jobs="" *flags:
    scripts/self_mutants.sh {{jobs}} {{flags}}

# The mutation driver (mutants/, decision 6101): cargo-mutants lists the mutants, one `gate` build
# holds them all as mutant schemata, and each mutant runs only the tests that reach its function.
# `just weir-mutants --help` for its flags.
[positional-arguments]
weir-mutants *args: _tmpdir-on-disk
    cargo build -q --release --locked --manifest-path mutants/Cargo.toml
    mutants/target/release/weir-mutants "$@"

# The driver's scratch tree goes under `TMPDIR` (else /tmp), which must be on disk
# (docs/agent/rules.md 21): every recipe that reaches `weir-mutants` (`deep`, `mutants-owed`,
# `mutants-diff`, `mutants`) depends on this, so a tmpfs one is refused before anything else runs
# (scripts/weir_mutants_test.sh); `background` puts its own `TMPDIR` on disk instead.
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

# Regenerates what a change moves and no hand writes, each by its own bless: the `.iface` files of
# std, selfhost/ and wgrep/ (the binary rebuilt until none moves: it embeds std's),
# src/stdlib/checked.txt, selfhost/std_names.weir, docs/corpus.md and docs/rule-examples.md, the
# inline-hint golden of tests/cli/, model/inside.txt and the numbers of docs/guarantees.md. A case of
# tests/cases/ is an answer somebody read: `WEIR_BLESS=1 cargo test --test cases` rewrites those alone. `just land`'s blessing is this recipe with `--but-model` (its model step
# writes the pin beside it) and fails where a file moves; run it on a branch merged with master,
# then commit. `LAZY_STD_USES` (src/surface/lazy.rs) is written by hand: the last line says when
# it is stale.
rebless but-model="": _host-room
    #!/usr/bin/env bash
    set -euo pipefail
    [ "{{by}}" != self ] || exec scripts/by_self.sh rebless
    export RUSTC_WRAPPER= CARGO_INCREMENTAL=0 WEIR_BLESS=1
    suite() { cargo test -q --profile gate "$@" >"$log" 2>&1 || { cat "$log" >&2; exit 1; }; }
    # `entries <entry>…`: the interfaces each program's load reaches, the loads side by side, each in
    # a copy of what they read, and taken over in the order named: the last says a module's text.
    entries() {
        local e k=0 line pids=() fit
        # A load of selfhost's takes up to 3.3 GiB, and six at once ended a runner of 16.
        fit=$(awk '/^MemAvailable/ { print int($2 / 4400000) }' /proc/meminfo)
        copies=$(mktemp -d "$PWD/target/bless.XXXXXX")
        for e in "$@"; do
            [ "$k" -lt "$((fit > 1 ? fit : 1))" ] || wait -n || true
            k=$((k + 1)); mkdir "$copies/$k"; cp -a --reflink=auto std selfhost wgrep "$copies/$k/"
            (cd "$copies/$k" && exec "$OLDPWD/target/release/weir" interface --bless "$e") >"$copies/$k.log" 2>&1 &
            pids+=($!)
        done
        for k in "${!pids[@]}"; do wait "${pids[k]}" || { cat "$copies/$((k + 1)).log" >&2; exit 1; }; done
        for ((k = 1; k <= $#; k++)); do
            while IFS= read -r line; do
                case $line in "wrote "*) line=${line#wrote } ;; *" is current") line=${line% is current} ;; *) continue ;; esac
                seen[$line]=1
                cmp -s "$copies/$k/$line" "$line" || cp "$copies/$k/$line" "$line"
            done <"$copies/$k.log"
        done
        rm -rf "$copies"
    }
    # `ifaces <pattern> [<entry>…]`: every tracked interface of the pattern, in as few loads as
    # reach them: a load blesses each module it reaches, the entries' nearly all.
    ifaces() {
        local f line; declare -A seen=()
        moved=0
        [ $# = 1 ] || entries "${@:2}"
        while IFS= read -r f; do
            [ -z "${seen[$f]:-}" ] || continue
            # A library whose exports a program without a `main` cannot hold is blessed alone.
            target/release/weir interface --bless "${f%.*}.weir" >"$log" 2>&1 \
                || target/release/weir interface --bless --lib "${f%.*}.weir" >"$log" 2>&1 || { cat "$log" >&2; exit 1; }
            while IFS= read -r line; do
                case $line in "wrote "*) line=${line#wrote } moved=1 ;; *" is current") line=${line% is current} ;; *) continue ;; esac
                seen[$line]=1
            done <"$log"
        done < <(git ls-files -- "$1")
    }
    copies=
    log=$(mktemp) && trap 'rm -rf "$log" ${copies:+"$copies"}' EXIT
    for round in 1 2 3 4 5; do
        cargo build -q --release
        ifaces 'std/*.iface'
        [ "$moved" = 1 ] || break
        [ "$round" != 5 ] || { echo "rebless: std's interfaces still move after $round rounds" >&2; exit 1; }
    done
    suite --no-run --lib --test spec --test cases --test selfhost
    facts=$(git hash-object src/stdlib/checked.txt)
    suite --lib checked_std_facts
    [ "$facts" = "$(git hash-object src/stdlib/checked.txt)" ] || cargo build -q --release
    # The effects and types of std that the front end written in Weir knows by name.
    suite --test selfhost -- std_names_are_current
    # A module's `may diverge` depends on what else is loaded: `asm` has the last word, then `weir`.
    # Between them they reach every module but the runtime's, a second each; one of fuzz/ or gate/
    # that none reaches is a whole tool's load.
    ifaces 'selfhost/*.iface' selfhost/tests.weir selfhost/gate.weir selfhost/fuzz.weir selfhost/mutants.weir selfhost/weir.weir selfhost/asm.weir
    ifaces 'wgrep/*.iface' wgrep/main.weir
    target/release/weir elaborate tests/surface/accept/A-inline-hints.weir >"$log"
    cmp -s "$log" tests/cli/inline-hints.elab || cat "$log" >tests/cli/inline-hints.elab
    suite --test spec
    if [ -z "{{but-model}}" ]; then
        env -u WEIR_BLESS MODEL_DIFF_PIN=1 just model-diff >"$log" 2>&1 || { cat "$log" >&2; exit 1; }
        python3 scripts/guarantees.py --write
        git status --short --untracked-files=no
        env -u WEIR_BLESS cargo test -q --profile gate --lib -- lazy_lines sugar_names >"$log" 2>&1 || { cat "$log" >&2; echo "rebless: LAZY_STD_USES (src/surface/lazy.rs) or a sugar name is stale: edit it by hand" >&2; exit 1; }
    fi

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
# play/ (its engine, the tutorial, the examples) and std's API reference under std/ (`weir
# doc --std`, its style.css given the site's fonts). `just playground-serve` serves it on
# localhost:8000 (Share falls back to links carrying the program); `just playground-dev` serves
# it with the share Worker and a local D1 database.
playground: landing playground-engine
    cp docs/tutorial.md playground/web/play/
    rm -rf playground/web/play/examples && for d in . bugs http bank kvstore durable; do mkdir -p playground/web/play/examples/$d && cp examples/$d/*.weir playground/web/play/examples/$d/; done
    rm -rf playground/web/std && WEIR_ROOT=$PWD target/selfhost/weir doc --std --out playground/web/std
    printf '@import url("../fonts.css");\n' | cat - playground/web/std/style.css > playground/web/std/style.css.fonts && mv playground/web/std/style.css.fonts playground/web/std/style.css

# The page's engine (playground/web/play/weir.js): the toolchain written in Weir, selfhost/play.weir,
# made a WebAssembly module by selfhost/wasm.weir, with std in its memory (playground/freeze.mjs). No
# Rust, clang or `wasm32` target: this tree's `weir` makes it (`just bootstrap`, where there is none or
# selfhost/ changed since). A brotli copy of an earlier one is removed: api.js serves the plain one until
# `just playground-site` writes it again.
playground-engine:
    [ -x target/selfhost/weir ] && [ -z "$(find selfhost std -name '*.weir' -newer target/selfhost/weir -print -quit)" ] || just bootstrap
    WEIR_ROOT=$PWD WEIR_BACKEND=own target/selfhost/weir build --unchecked -O selfhost/wasm.weir -o target/selfhost/wasm
    target/selfhost/wasm -Os selfhost/play.weir -o target/selfhost/play.wasm
    cp selfhost/wasm/host.js playground/web/play/
    node playground/freeze.mjs target/selfhost/play.wasm playground/web/play/weir.wasm
    rm -f playground/web/play/weir.wasm.br

# The landing page alone (playground/web/index.html), from its template and sample programs
# (playground/landing/): the edit loop for the page's text, with `python3 -m http.server -d
# playground/web`.
landing:
    node playground/landing/build.mjs

# The site as it ships: `playground`, then the engine's brotli-11 copy api.js serves in its place
# (playground/brotli.mjs; about 30 s).
playground-site: playground
    node playground/brotli.mjs playground/web/play/weir.wasm

playground-serve: playground
    python3 -m http.server -d playground/web 8000

playground-dev: playground-site
    cd playground && npx wrangler@4 d1 migrations apply weir-shares --local && npx wrangler@4 dev --port 8000

# The page's engine answers what `weir` prints, both of selfhost/, over examples/, playground/landing/,
# tests/std/ and tests/surface/ (playground/smoke.mjs).
playground-smoke: playground-engine
    WEIR=$(WEIR_BY=self scripts/weir.sh) node playground/smoke.mjs

# The suites of selfhost/, or the named ones, each run whatever an earlier one found; the ones that
# sample take their samples (`WEIR_SELFHOST_STEP=1` before it: the whole, as `just background` does).
selfhost *suites:
    #!/usr/bin/env bash
    set -uo pipefail
    export CARGO_INCREMENTAL=0 XDG_CACHE_HOME={{test_cache}}
    bad=()
    for s in {{ if suites == "" { selfhost_suites } else { suites } }}; do
        t=$SECONDS; cargo test -q --profile gate --test "$s" || bad+=("$s")
        echo "selfhost: $s: $((SECONDS - t)) s"
    done
    [ ${#bad[@]} = 0 ] && echo "selfhost: ok" || { echo "selfhost: FAILED: ${bad[*]}" >&2; exit 1; }

# A program compiled by the compiler written in Weir, in seconds and with no clang past the runtime's
# two objects: `just selfhost-build selfhost/check.weir check`. The compiler is target/selfhost/asm,
# which the Rust `weir` builds the first time and which builds itself again after a change.
selfhost-build main out *flags:
    #!/usr/bin/env bash
    set -euo pipefail
    # As it was made last: `just bootstrap` has a change of the compiler compile.
    [ "{{by}}" != self ] || exec env WEIR_ROOT="$PWD" WEIR_BACKEND=own target/selfhost/weir build --unchecked {{flags}} "{{main}}" -o "{{out}}"
    dir=target/selfhost; mkdir -p $dir
    libs=$(for l in libc.so.6 libm.so.6; do clang -print-file-name=$l; done)
    by() { "$1" {{flags}} "$2" $dir/rt.o $dir/rt_dev.o $libs -o "$3"; }
    clang -O1 -w -pthread -c src/native/rt.c -o $dir/rt.o
    clang -O1 -w -pthread -c src/native/rt_dev.c -o $dir/rt_dev.o
    if [ ! -x $dir/asm ] || { [ -n "$(find selfhost std -name '*.weir' -newer $dir/asm -print -quit)" ] && ! { by $dir/asm selfhost/asm.weir $dir/asm.new && mv $dir/asm.new $dir/asm; }; }; then
        cargo build -q --release
        target/release/weir build selfhost/asm.weir -o $dir/asm
    fi
    by $dir/asm "{{main}}" "{{out}}"

# The toolchain written in Weir makes itself (docs/selfhosting.md), with no C toolchain on the PATH:
# weir1 by the last one (target/selfhost/weir, where a release's may be put; the Rust `weir` and clang
# where there is none), weir2 by weir1 and weir3 by weir2; the result is target/selfhost/weir. Where weir2
# and weir3 are not one file it fails (exit 1) and names the first function that differs; where weir2
# refuses its own source it fails too (exit 3). The words, among them `from=<weir>`, `rust`, `diverse`
# and `diff <a> <b>`, are in scripts/bootstrap.py.
bootstrap *words:
    @cd "{{invocation_directory()}}" && python3 "{{justfile_directory()}}/scripts/bootstrap.py" {{words}}

# Programs that hang where a native scheduler loses a wake, `runs` times each on both runtimes and
# devices, with pauses at every lock and step of a nap (scripts/rt_jitter.py).
rt-jitter runs="12": bootstrap
    @cd "{{justfile_directory()}}" && cargo build -q --release && python3 scripts/rt_jitter.py {{runs}}

# The `weir` written in Weir, for every directory of yours: one file with std and the runtime in it,
# which needs nothing beside it. `just bootstrap` makes it where the last is older than its sources.
install-self dir=(home_directory() / ".local/bin"):
    #!/usr/bin/env bash
    set -euo pipefail
    made=target/selfhost/weir
    [ -e $made ] && [ -z "$(find selfhost std docs/core.md docs/surface.md -type f -newer $made -print -quit)" ] || just bootstrap
    mkdir -p "{{dir}}"
    cp $made "{{dir}}/weir.new"
    mv "{{dir}}/weir.new" "{{dir}}/weir"
    echo "$("{{dir}}/weir" --version) in {{dir}}/weir"

# The release's archives for Linux on x86-64 and aarch64, with their checksums, in target/release-weir:
# made from this commit by the self-hosted `weir` alone, the same bytes each time (scripts/release.sh).
release-self:
    scripts/release.sh target/selfhost/weir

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
# the engine as a browser gets it: `br` means api.js's brotli copy went out; `zstd` or `gzip` means
# Cloudflare re-encoded it, about a third larger.
playground-deploy: playground-site
    cd playground && npx wrangler@4 whoami > /dev/null && npx wrangler@4 d1 migrations apply weir-shares --remote && npx wrangler@4 deploy
    curl -sS -o /dev/null -H 'Accept-Encoding: gzip, deflate, br, zstd' -w 'engine as a browser gets it: %{content_type}, %header{content-encoding}, %{size_download} bytes\n' https://weir-lang.org/play/weir.wasm

# Std's Unicode tables against the files of tests/unicode/ucd (selfhost/unicode.weir); `--write` writes them.
unicode *flags:
    @mkdir -p target/by-self
    @WEIR_ROOT="$PWD" WEIR_BACKEND=own "$(scripts/weir.sh)" build -O selfhost/unicode.weir -o target/by-self/unicode
    @target/by-self/unicode {{flags}}

# The tree-sitter grammar (editors/tree-sitter-weir/): regenerate its parser, run its corpus,
# then parse every tracked `.weir` file (spikes/ and `//~ ERROR S-Parse` cases aside) and every
# program of docs/tutorial.md and docs/reference.md, failing on any ERROR or MISSING node. Needs
# the `tree-sitter` CLI and a C compiler.
tree-sitter:
    python3 scripts/tree_sitter.py
