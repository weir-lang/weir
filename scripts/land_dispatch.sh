#!/usr/bin/env bash
# `just land`'s dispatcher (decisions 10611, 10613, 12350): the cpus, the jobs that hold some,
# and the test binaries, sourced by the recipe. Run alone on a built tree,
# `bash scripts/land_dispatch.sh <tree> <logs dir> [<costs file>]` runs every test binary of
# `cargo test --profile gate` there as the landing does, printing each one's line, and exits 1
# when one failed.
#
# The cpus are the caller's affinity mask, a core's threads side by side, handed out by whole
# cores. Which queued job starts on which cpus, and which running test binary takes freed ones,
# is scripts/land_sched.py's `plan`; this file runs what it decides.
sched=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/land_sched.py

cpus=()
for r in $(sed -n 's/^Cpus_allowed_list:[[:space:]]*//p' /proc/self/status | tr , ' '); do cpus+=($(seq "${r%-*}" "${r#*-}")); done
declare -A rank=() core=()
mapfile -t cpus < <(for c in "${cpus[@]}"; do t=/sys/devices/system/cpu/cpu$c/topology; echo "$(cat "$t/physical_package_id" 2>/dev/null || echo 0) $(cat "$t/core_id" 2>/dev/null || echo "$c") $c"; done | sort -k1,1n -k2,2n -k3,3n)
for i in "${!cpus[@]}"; do read -r p k c <<<"${cpus[$i]}"; cpus[$i]=$c rank[$c]=$i core[$c]=$p:$k; done
widest=${#cpus[@]} percore=$(( ${#cpus[@]} / $(printf '%s\n' "${core[@]}" | sort -u | wc -l) ))
all=$(IFS=,; echo "${cpus[*]}") free=("${cpus[@]}")
# `give <list>`: those cpus, free again.
give() { local c; for c in ${1//,/ }; do free+=("$c"); done; free=($(for c in "${free[@]}"; do echo "${rank[$c]} $c"; done | sort -n | cut -d' ' -f2)); }
# `claim <list>`: those free cpus, now held.
claim() { local c; declare -A t=(); for c in ${1//,/ }; do t[$c]=1; done; free=($(for c in "${free[@]}"; do [ -n "${t[$c]:-}" ] || echo "$c"; done)); }
# The cpus of a step that holds none: those no step holds, else every one.
loose() { if [ ${#free[@]} -gt 0 ]; then (IFS=,; echo "${free[*]}"); else echo "$all"; fi; }

# What each job that holds cpus spent at the last landing, in CPU-seconds, and its longest case, in
# seconds, where its cases go through what looks at its cpus (`costs_read <file>`).
declare -A cost=() long=()
costs_read() { local k v l; [ ! -s "$1" ] || while read -r k v l; do cost[$k]=$v; [ -z "$l" ] || long[$k]=$l; done <"$1"; }
# `whole <id>`: that job samples at most landings and at this one runs all it has, several times the
# work: it is planned by what it spent when it last did, kept as `<id>+`, or as ever until it has.
wholes=()
swap() {
    local c=${cost[$1]:-} l=${long[$1]:-} w=$1+
    cost[$1]=${cost[$w]:-$c} long[$1]=${long[$w]:-$l} cost[$w]=$c long[$w]=$l
}
whole() { wholes+=("$1"); swap "$1"; }
# What each job that held cpus spent here replaces it (`costs_write <file>`).
costs_write() { { for k in "${!spent[@]}"; do cost[$k]=${spent[$k]}; done; for k in "${wholes[@]}"; do swap "$k"; done; for k in "${!cost[@]}"; do [ -z "${cost[$k]}" ] || echo "$k ${cost[$k]} ${long[$k]:-}"; done; } >"$1.new" && mv "$1.new" "$1"; }

# `widening <id>`: what lets a job run a case on each cpu it is given, however late, up to the
# mask's (tests/common/ `par_map`, scripts/matrices.py), and leave how long its longest one took.
widening() { echo "WEIR_TEST_WIDEST=$widest WEIR_TEST_LONGEST=$logs/cpu/$1.longest"; }
# `launch <id> <cpus> <dir> <log> <command…>`: the job in <dir> on those cpus, in its own process
# group (each job is one, so a signal reaches all of it), its output in <log>; a job holding cpus
# leaves what its process tree spent, its children's line of `times`.
declare -A running=() pid_of=() id_of=() held=() rc=() began=() spent=() workers=() ran=() uses=() capdir=() planned=()
launch() {
    local id=$1 cpus=$2 dir=$3 log=$4
    shift 4
    [ -z "${held[$id]:-}" ] || set -- env $(widening "$id") bash -c '"${@:2}"; c=$?; times >"$1"; exit $c' times "$logs/cpu/$id" "$@"
    # A job of a shell's background starts ignoring these, and a test's program would with it.
    (cd "$dir" && exec taskset -c "$cpus" setsid env --default-signal=INT,QUIT "$@") >"$log" 2>&1 &
    pid_of[$id]=$! id_of[$!]=$id running[$!]=1 began[$id]=$SECONDS
}
# `start_bin <id> <cpus>`: test binary `t:<name>` as cargo would have run it (its directory,
# environment and arguments, recorded by the runner below), its tests on `workers[<id>]` threads.
start_bin() {
    local d=${capdir[$1]} envs argv
    mapfile -d '' -t envs <"$d/env"; mapfile -d '' -t argv <"$d/argv"
    launch "$1" "$2" "$(<"$d/cwd")" "$cap/${1#t:}.log" env -i "${envs[@]}" $(widening "$1") WEIR_TEST_JOBS="${workers[$1]}" RUST_TEST_THREADS="${workers[$1]}" "${argv[@]}"
}
# `runner <file>`: the test step's cargo runner (decision 10611). It records how cargo runs a test
# binary (its directory, environment and arguments) under $WEIR_LAND_CAPTURE, and runs nothing.
runner() {
    cat >"$1" <<'EOF'
#!/usr/bin/env bash
d=$WEIR_LAND_CAPTURE/$(printf %03d "$(ls "$WEIR_LAND_CAPTURE" | wc -l)")
mkdir "$d" && pwd >"$d/cwd" && env -0 -u WEIR_LAND_CAPTURE >"$d/env" && printf '%s\0' "$@" >"$d/argv"
EOF
    chmod +x "$1"
}
# The test binaries a landing leaves to `just background`'s `check` on master (decision 16340):
# sweeps that set a landing's length, a third of its CPU-seconds, and refused none on record. The
# recipe takes `std_demand` out where the merge moves a std module (decision 16407).
later=" steps por incremental_sweep std_base std_demand steer fmt_widths "
# `built <args>…`: cargo's messages of the test binaries of each `cargo test <args>`.
built() { local a; for a; do env RUSTC_WRAPPER= CARGO_INCREMENTAL=0 cargo test -q --profile gate $a --no-run --message-format=json 2>/dev/null; done; }
# `queue_bins <tree>`: every binary the capture under $cap/run holds but those of `later`, queued
# as `t:<name>`.
queue_bins() {
    local x l d
    declare -A label=()
    while read -r x l; do [ -z "$x" ] || label[$x]=$l; done <<<"$(cd "$1" && built "" ${selfhost:+"$selfhost"} | python3 -c 'import json, sys; [print(a["executable"], {"lib": "lib", "test": a["target"]["name"]}.get(a["target"]["kind"][0], "bin-" + a["target"]["name"])) for a in map(json.loads, filter(lambda l: l.startswith("{"), sys.stdin)) if a.get("executable")]')"
    tleft=0
    for d in "$cap"/run/*; do
        [ -e "$d/argv" ] || continue
        x=$(head -zn1 "$d/argv" | tr -d '\0') && l=${label[$x]:-${x##*/}}
        case $later in *" $l "*) continue ;; esac
        capdir[t:$l]=$d
        queue+=("t:$l")
        tleft=$((tleft + 1))
    done
}
# `bin_ended`: test binary $ended's line in $tlog; when it failed its log in `tfail`, and said at once.
bin_ended() {
    tleft=$((tleft - 1))
    printf '%s: exit %s, %s s, %s CPU-s on cpus %s (log %s)\n' "${ended#t:}" "${rc[$ended]}" "$((SECONDS - began[$ended]))" "${spent[$ended]:-?}" "${held[$ended]}" "$cap/${ended#t:}.log" >>"$tlog"
    [ "${rc[$ended]}" = 0 ] || {
        tfail+=("$cap/${ended#t:}.log")
        echo "land: ${ended#t:} failed, $tleft binaries to go (log $cap/${ended#t:}.log)" >&2
    }
}

# A short suite (scripts/land_sched.py `SHORT`), by what it spent last, or one that runs with them.
read -r most_short early <<<"$(python3 "$sched" short)"
short() { case " $early " in *" $1 "*) return ;; esac; [ "${1#t:}" != "$1" ] && [ -n "${cost[$1]:-}" ] && [ "${cost[$1]}" -le "$most_short" ]; }
# `below <pid>…`: every process they started, however deep and in whatever group.
below() { ps -eo pid=,ppid= | awk -v of="$*" 'BEGIN { n = split(of, q, " "); for (i = 1; i <= n; i++) in_[q[i]] = 1 } { p[NR] = $1; pp[NR] = $2 } END { do { more = 0; for (i = 1; i <= NR; i++) if (!(p[i] in in_) && (pp[i] in in_)) { in_[p[i]] = 1; print p[i]; more = 1 } } while (more) }'; }
# Ends each job and what it started: a case runs its programs in groups of their own, and one that
# outlived a stopped landing kept the lock from the next.
strays=()
halt() {
    local p
    [ $# = 0 ] || strays+=($(below "$@"))
    for p; do kill -TERM -- "-$p" 2>/dev/null || kill -TERM "$p" 2>/dev/null; done
    [ ${#strays[@]} = 0 ] || kill -TERM "${strays[@]}" 2>/dev/null
}
# `stop_at_failure`: after a job failed nothing long starts or runs on (`cut`); the short suites do,
# whose own failures are minutes away and would each cost a landing more. What passed is on record.
declare -A cut=()
stop_at_failure() {
    local id p short_ones=()
    stopped=1 tleft=0
    for id in "${queue[@]}"; do if short "$id"; then short_ones+=("$id"); tleft=$((tleft + 1)); else cut[$id]=1; fi; done
    queue=("${short_ones[@]}")
    for p in "${!running[@]}"; do
        id=${id_of[$p]}
        if short "$id"; then tleft=$((tleft + 1)); continue; fi
        cut[$id]=1
        strays=()
        halt "$p"
        # One that finishes its work on SIGTERM is ended after ten seconds, by what holds no lock.
        (exec 9>&-; sleep 10; kill -KILL -- "-$p"; kill -KILL "${strays[@]}") 2>/dev/null &
        disown
    done
    echo "land: stopped at a failure${cut[*]:+; not run to their end: $(printf '%s\n' "${!cut[@]}" | grep -vx warm | sed 's/^t://' | sort | tr '\n' ' ')}" >&2
}

# `reap`: waits for a job to end; `ended` names it, `rc[<id>]` is its status, its cpus are free.
# Meanwhile what the jobs use is looked at, and cpus that one leaves idle go to the others.
reap() {
    local p c u s
    ended=""
    until [ -n "$ended" ]; do
        p=""
        [ -z "$watcher" ] || kill -0 "$watcher" 2>/dev/null || looked
        [ -n "$watcher" ] || [ ${#planned[@]} = 0 ] || look
        # The `wait -n` of bash 5.2 never names a job that ended while the shell did something else,
        # which keeps its status: a landing there waited for one for ever.
        for u in "${!running[@]}"; do kill -0 "$u" 2>/dev/null || { p=$u; break; }; done
        if [ -n "$p" ]; then wait "$p"; c=$?; else wait -n -p p; c=$?; fi
        if [ -z "${p:-}" ]; then
            # No child is left: each that runs still, by our count, has ended.
            [ ${#running[@]} != 0 ] || return 0
            for p in "${!running[@]}"; do break; done
            wait "$p"; c=$?
        fi
        [ -z "${running[$p]:-}" ] || ended=${id_of[$p]}
    done
    rc[$ended]=$c; unset "running[$p]" "planned[$ended]"
    [ ${#planned[@]} != 0 ] || [ -z "$watcher" ] || { kill "$watcher" 2>/dev/null; watcher=""; }
    [ -n "${held[$ended]:-}" ] || return 0
    give "${held[$ended]}"
    # One stopped in the middle says nothing of what it costs.
    [ -z "${cut[$ended]:-}" ] || return 0
    unset "long[$ended]"
    [ ! -s "$logs/cpu/$ended.longest" ] || long[$ended]=$(<"$logs/cpu/$ended.longest")
    { read -r _; read -r u s; } 2>/dev/null <"$logs/cpu/$ended" &&
        spent[$ended]=$(awk -v u="$u" -v s="$s" 'function t(x) { split(x, a, "m"); return a[1] * 60 + a[2] } BEGIN { printf "%d", t(u) + t(s) + 1 }')
}
# `look`: starts half a minute's look at the jobs that hold cpus; `looked` reads what it saw, what
# each spent (`ran`) and the cpus' worth it used (`uses`), and hands out by it.
watcher=""
look() {
    local id of=()
    for id in "${!planned[@]}"; do of+=("$id=${pid_of[$id]}"); done
    (exec 9>&-; exec python3 "$sched" watch "${WEIR_LAND_LOOK:-30}" "${of[@]}") >"$logs/cpu/looks" 2>/dev/null &
    watcher=$!
}
looked() {
    local id s u
    wait "$watcher" 2>/dev/null
    watcher=""
    while read -r id s u; do [ -z "${planned[$id]:-}" ] || { ran[$id]=$s uses[$id]=$u; }; done <"$logs/cpu/looks"
    hand_out
}
# `cored <list>`: those cpus, a core's joined by `,` and the cores by `/`.
cored() { local c k=""; for c in ${1//,/ }; do [ "${core[$c]}" = "$k" ] && printf ',%s' "$c" || printf '%s%s' "${k:+/}" "$c"; k=${core[$c]}; done; }
# `pin <id>`: the job's processes on the cpus it holds now. What a case runs in a group of its own
# ends where it began: it may have asked how many cpus there are.
pin() { local p; for p in $(pgrep -g "${pid_of[$1]}"); do taskset -apc "${held[$1]}" "$p" >/dev/null 2>&1; done; }
# `facts <id>`: a job's CPU-seconds and its longest case.
facts() { echo "${cost[$1]:--} ${long[$1]:--}"; }
# `hand_out`: what `plan` decides for the queued jobs and the running ones it started, `pending`
# CPU-seconds still to be queued; a job takes freed cpus or leaves some, its processes re-pinned. A
# job starts through the caller's `start <id> <cpus>`. A plan that fails stops this shell with
# SIGTERM (the landing's interruption), not a landing waiting on nothing.
hand_out() {
    local id k c w p out
    [ ${#queue[@]} -gt 0 ] || [ ${#planned[@]} -gt 0 ] || return 0
    out=$({
        echo "mask ${#cpus[@]} $percore"
        printf 'free'; for c in "${free[@]}"; do [ "${core[$c]}" = "${k:-}" ] && printf ',%s' "$c" || printf ' %s' "$c"; k=${core[$c]}; done; echo
        echo "pending ${pending:-0}"
        for id in "${queue[@]}"; do echo "queue $id $(facts "$id")"; done
        for id in "${!planned[@]}"; do echo "run $id $(facts "$id") $(cored "${held[$id]}") ${workers[$id]} ${ran[$id]:-0} ${uses[$id]:--}"; done
    } | python3 "$sched" plan) || { echo "land: $sched plan failed" >&2; kill -TERM $$; return 1; }
    [ -n "$out" ] || return 0
    while read -r k id c w; do
        if [ "$k" = take ]; then
            held[$id]=$(for p in ${held[$id]//,/ }; do case ,$c, in *",$p,"*) ;; *) echo "$p" ;; esac; done | paste -sd,)
            give "$c"; pin "$id"
            continue
        fi
        claim "$c"
        if [ "$k" = start ]; then
            queue=($(for p in "${queue[@]}"; do [ "$p" = "$id" ] || echo "$p"; done))
            held[$id]=$c workers[$id]=$w planned[$id]=1
            start "$id" "$c"
        else
            held[$id]+=",$c"
            pin "$id"
        fi
    done <<<"$out"
}

# Alone: every test binary of the tree in $1, its logs and lines under $2.
if [ "${BASH_SOURCE[0]}" = "$0" ]; then
    set -uo pipefail
    tree=$(cd "$1" && pwd) logs=$(mkdir -p "$2" && cd "$2" && pwd) costs=${3:-$2/costs}
    cap=$logs/tests tlog=$logs/tests.log
    queue=() tfail=() pending=0
    mkdir -p "$logs/cpu" "$cap/run"
    runner "$logs/runner"
    costs_read "$costs"
    host=$(cd "$tree" && rustc -vV | sed -n 's/^host: //p')
    (cd "$tree" && env RUSTC_WRAPPER= CARGO_INCREMENTAL=0 WEIR_LAND_CAPTURE="$cap/run" cargo test -q --profile gate --no-fail-fast --config "target.$host.runner = ['$logs/runner']") >"$tlog" 2>&1 || { echo "land_dispatch: the capture failed; see $tlog" >&2; exit 1; }
    start() { start_bin "$@"; }
    queue_bins "$tree"
    t0=$SECONDS
    hand_out
    while [ "$tleft" != 0 ]; do
        reap
        [ -n "$ended" ] || { echo "land_dispatch: no binary runs, $tleft queued" >&2; exit 1; }
        bin_ended; hand_out
    done
    costs_write "$costs"
    grep -E '^[^ ]+: exit [0-9]+, ' "$tlog"
    echo "land_dispatch: ${#cpus[@]} cpus, $((SECONDS - t0)) s${tfail[*]:+; failed: ${tfail[*]}}"
    [ ${#tfail[@]} = 0 ]
fi
