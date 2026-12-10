#!/usr/bin/env bash
# Measures HTTP servers on 127.0.0.1 with oha, and prints a markdown report. See README.md.
#
#   bench/http/run.sh [-o DIR]                        the four servers below, built by `make -C bench/http`
#   bench/http/run.sh [-o DIR] NAME=COMMAND...        free port, appended to COMMAND
#   bench/http/run.sh [-o DIR] NAME@PORT=COMMAND...   fixed port; COMMAND already listens there
#
# COMMAND is run by `bash -c` under taskset (SERVER_CPUS). Weir servers have their port built in,
# so they use NAME@PORT (build them first: make -C bench/http weir).
#   bench/http/run.sh 'tokio=bench/http/tokio/target/release/server' \
#                     'uring-2t=bench/http/uring/server -t 2' \
#                     'weir-evented-uring@18101=env WEIR_DEVICE=uring bench/http/weir/bin/evented'
# Raw oha, strace and perf output stays in DIR (-o; default a fresh temp dir); the report goes to
# stdout. SMOKE=1 runs every step briefly, to show that each server answers and each number
# parses: its report gives no throughput.
set -uo pipefail
set -m # job control: every server runs in its own process group, so its tree can be signalled

HERE=$(cd "$(dirname "$0")" && pwd)
SMOKE=${SMOKE:-0}
if [ "$SMOKE" = 1 ]; then
	: "${REPS:=1}" "${WARM_S:=1}" "${MEAS_S:=1}" "${REQ_SYS:=2000}" "${REQ_PERF:=20000}" "${QUIET:=0}"
fi
SERVER_CPUS=${SERVER_CPUS:-0-1}   # the servers (2-worker servers, and the blocking pool too)
LOAD_CPUS=${LOAD_CPUS:-4-15}      # oha, holdconns.py
CFGS=${CFGS:-"ka64 ka255 nka64"}   # keep-alive at 64 and 255 connections; no keep-alive at 64
REPS=${REPS:-3}                    # each measured configuration, this many times
WARM_S=${WARM_S:-2}                # warm-up before each measured run
MEAS_S=${MEAS_S:-10}               # measured run, seconds (oha -z)
CONNS=${CONNS:-64}                 # memory measure: idle keep-alive connections
REQ_SYS=${REQ_SYS:-10000}          # oha -n 10000 -c 64 keep-alive, under strace
REQ_PERF=${REQ_PERF:-200000}       # oha -n 200000 -c 64 keep-alive, under perf stat and perf record
QUIET=${QUIET:-4}                  # one-minute load average to wait for before each server; 0 does not wait
LOAD_MAX=${LOAD_MAX:-4}            # at or above this load at a server's start, its throughput is not reported
QUIET_WAIT=${QUIET_WAIT:-600}     # seconds to wait for QUIET before refusing
export SERVER_CPUS LOAD_CPUS REPS WARM_S MEAS_S REQ_SYS REQ_PERF SMOKE LOAD_MAX

usage() {
	echo "usage: $0 [-o DIR] NAME=COMMAND... | NAME@PORT=COMMAND..." >&2
	exit 2
}

out=""
while getopts "o:" opt; do
	case $opt in
	o) out=$OPTARG ;;
	*) usage ;;
	esac
done
shift $((OPTIND - 1))
if [ $# -eq 0 ]; then
	set -- "weir-evented-uring@18101=env WEIR_DEVICE=uring $HERE/weir/bin/evented" \
		"tokio=$HERE/tokio/target/release/server" \
		"axum=$HERE/axum/target/release/server" \
		"uring-2t=$HERE/uring/server -t 2"
	for bin in weir/bin/evented tokio/target/release/server axum/target/release/server uring/server; do
		[ -x "$HERE/$bin" ] || {
			echo "run.sh: $HERE/$bin is not built: make -C bench/http (WEIR=… for the weir binary)" >&2
			exit 2
		}
	done
fi

for tool in oha strace perf taskset curl python3 pgrep ss timeout; do
	command -v "$tool" >/dev/null || {
		echo "run.sh: required tool not found: $tool" >&2
		exit 2
	}
done

# Throughput and latency taken beside a building host measure the host: wait for it to be quiet,
# and refuse when it does not quiet down. QUIET=0 does not wait; then the report gives the
# throughput of no server whose start found the load at LOAD_MAX or above.
wait_quiet() { # 0 once the one-minute load average is under QUIET, 1 after QUIET_WAIT seconds
	local waited=0 load
	[ "$QUIET" != 0 ] || return 0
	while load=$(cut -d' ' -f1 /proc/loadavg) && ! awk -v l="$load" -v q="$QUIET" 'BEGIN { exit !(l < q) }'; do
		[ "$waited" -lt "$QUIET_WAIT" ] || return 1
		sleep 5
		waited=$((waited + 5))
	done
}
wait_quiet || {
	echo "run.sh: one-minute load average $(cut -d' ' -f1 /proc/loadavg), not under QUIET=$QUIET after $QUIET_WAIT s: not measuring (QUIET=0 runs anyway, and the report then gives only the per-request counters)" >&2
	exit 2
}

names=()
cmds=()
fixeds=()
for spec in "$@"; do
	case $spec in
	*=*) ;;
	*)
		echo "run.sh: expected NAME=COMMAND or NAME@PORT=COMMAND, got: $spec" >&2
		exit 2
		;;
	esac
	head=${spec%%=*}
	name=${head%%@*}
	fixed=""
	[ "$name" != "$head" ] && fixed=${head#*@}
	[[ $name =~ ^[A-Za-z0-9_.-]+$ ]] || {
		echo "run.sh: bad server name: $name" >&2
		exit 2
	}
	[[ -z $fixed || $fixed =~ ^[0-9]+$ ]] || {
		echo "run.sh: bad port in $head" >&2
		exit 2
	}
	names+=("$name")
	fixeds+=("$fixed")
	cmds+=("${spec#*=}")
done

[ -n "$out" ] || out=$(mktemp -d "${TMPDIR:-/tmp}/weir-http-bench.XXXXXX")
mkdir -p "$out" || exit 2

pids=() # processes started here; stopped on exit
cleanup() {
	local p
	for p in "${pids[@]}"; do
		stop_pid "$p"
	done
}
trap cleanup EXIT
trap 'exit 130' INT TERM HUP

alive() { # pid: running or stopped, not zombie
	[ -r "/proc/$1/status" ] && ! grep -q '^State:[[:space:]]*Z' "/proc/$1/status" 2>/dev/null
}

stop_pid() { # pid: TERM the process group (or the process), then KILL what is left
	local pid=$1 i
	[ -n "$pid" ] || return 0
	kill -TERM -- "-$pid" 2>/dev/null || kill -TERM "$pid" 2>/dev/null
	for i in $(seq 50); do
		alive "$pid" || break
		sleep 0.1
	done
	wait "$pid" 2>/dev/null
	kill -KILL -- "-$pid" 2>/dev/null
	return 0
}

stop_traced() { # strace pid: TERM the traced server so strace writes its summary, then reap it
	local spid=$1 child="" i
	read -r child < <(pgrep -P "$spid" | head -n 1) 2>/dev/null
	[ -n "$child" ] && kill -TERM "$child" 2>/dev/null
	for i in $(seq 100); do
		alive "$spid" || break
		sleep 0.1
	done
	if alive "$spid"; then
		kill -KILL "$spid" 2>/dev/null
	fi
	wait "$spid" 2>/dev/null
	return 0
}

stop_perf() { # perf pid: INT so perf writes its counts, then reap it
	kill -INT "$1" 2>/dev/null
	wait "$1" 2>/dev/null
	return 0
}

free_port() {
	python3 -c 'import socket; s = socket.socket(); s.bind(("127.0.0.1", 0)); print(s.getsockname()[1])'
}

choose_port() { # fixed-port-or-empty: the port this server listens on
	if [ -n "$1" ]; then echo "$1"; else free_port; fi
}

wait_port() { # port pid: 0 once the port accepts, 1 if pid dies first or it never does
	local port=$1 pid=$2 i
	for i in $(seq 100); do
		alive "$pid" || return 1
		if (exec 3<>"/dev/tcp/127.0.0.1/$port") 2>/dev/null; then
			return 0
		fi
		sleep 0.1
	done
	return 1
}

rss_kb() { # pid: resident set size in KiB
	awk '/^VmRSS:/ { print $2 }' "/proc/$1/status" 2>/dev/null
}

fail() { # name message...: record the failure; the report shows it
	local name=$1
	shift
	echo "$*" >>"$out/$name.error"
	echo "run.sh: $name: $*" >&2
}

# wait_port_free PORT: 0 once nothing listens on PORT. A stopped io_uring server can leave its
# listener in LISTEN for ~10 ms after reaping (the ring's asynchronous teardown still holds the
# pending accept's file); a launch in that window fails with EADDRINUSE, and the probe in
# wait_port then reaches the dead server's listener. Waits up to 5 s.
wait_port_free() {
	local port=$1 i
	for i in $(seq 50); do
		[ -z "$(ss -Htln "sport = :$port")" ] && return 0
		sleep 0.1
	done
	return 1
}

# launch CMD PORT PASS LOG [STRACE_OUT]: start the server under taskset; sets LAST to its pid.
# PASS=1 appends the port to CMD. With STRACE_OUT the server runs under `strace -c -f`, and LAST
# is strace's pid. taskset execs and bash -c execs a single command, so the pid is the server's.
launch() {
	local cmd=$1 port=$2 pass=$3 log=$4 sout=$5 run=$1
	[ "$pass" = 1 ] && run="$cmd $port"
	wait_port_free "$port" || echo "run.sh: port $port still has a listener; launching anyway" >&2
	if [ -n "$sout" ]; then
		strace -c -f -o "$sout" taskset -c "$SERVER_CPUS" bash -c "$run" >"$log" 2>&1 </dev/null &
	else
		taskset -c "$SERVER_CPUS" bash -c "$run" >"$log" 2>&1 </dev/null &
	fi
	LAST=$!
	pids+=("$LAST")
}

# check_routes PORT: the routes and keep-alive, with curl. Prints what is wrong; 0 when all right.
check_routes() {
	local port=$1 root="http://127.0.0.1:$port/" len="http://127.0.0.1:$port/len/16" got
	got=$(curl -sS --max-time 5 "$root") || { echo "GET /: curl failed"; return 1; }
	[ "$got" = "hello, weir" ] || { echo "GET /: got [$got]"; return 1; }
	got=$(curl -sS --max-time 5 "$len") || { echo "GET /len/16: curl failed"; return 1; }
	[ "$got" = "xxxxxxxxxxxxxxxx" ] || { echo "GET /len/16: got [$got]"; return 1; }
	got=$(curl -sS --max-time 5 -o /dev/null -w '%{http_code}' "http://127.0.0.1:$port/nope") || true
	[ "$got" = 404 ] || { echo "GET /nope: status [$got], want 404"; return 1; }
	got=$(curl -sS --max-time 5 --http1.1 "$root" "$len") || { echo "keep-alive: curl failed"; return 1; }
	[ "$got" = $'hello, weir\nxxxxxxxxxxxxxxxx' ] || { echo "keep-alive bodies: got [$got]"; return 1; }
	got=$(curl -sS --max-time 5 --http1.1 -o /dev/null -w '%{num_connects}\n' "$root" \
		-o /dev/null -w '%{num_connects}\n' "$len") || { echo "keep-alive: curl failed"; return 1; }
	[ "$got" = $'1\n0' ] || { echo "keep-alive connects: got [$got], want [1 0]"; return 1; }
	echo "routes and keep-alive ok"
}

# holdconns PORT PID: CONNS idle keep-alive connections; sets HOLD to the holder's pid.
holdconns() {
	python3 "$HERE/holdconns.py" "$1" "$CONNS" >"$out/$2.hold" 2>&1 </dev/null &
	HOLD=$!
	pids+=("$HOLD")
	local i
	for i in $(seq 300); do
		grep -q '^ready' "$out/$2.hold" 2>/dev/null && break
		alive "$HOLD" || break
		sleep 0.1
	done
	grep -q '^ready' "$out/$2.hold" 2>/dev/null
}

# oha_run PORT CONNS KA FILE OHA-ARGS...: one oha run under LOAD_CPUS; KA is ka or nka.
oha_run() {
	local port=$1 conns=$2 ka=$3 file=$4 flag=()
	shift 4
	[ "$ka" = nka ] && flag=(--disable-keepalive)
	timeout 120 taskset -c "$LOAD_CPUS" oha "$@" -c "$conns" "${flag[@]}" --no-tui \
		--output-format json "http://127.0.0.1:$port/" >"$file" 2>"$file.err"
}

cfg_conns() { case $1 in ka255) echo 255 ;; *) echo 64 ;; esac; }
cfg_ka() { case $1 in nka64) echo nka ;; *) echo ka ;; esac; }

# memory NAME CMD PASS FIXED: idle RSS, then RSS with CONNS idle keep-alive connections. The
# server must answer the routes first.
memory() {
	local name=$1 cmd=$2 pass=$3 port pid idle conns
	port=$(choose_port "$4")
	launch "$cmd" "$port" "$pass" "$out/$name.mem.log" ""
	pid=$LAST
	if ! wait_port "$port" "$pid"; then
		fail "$name" "server did not accept on port $port (see $name.mem.log)"
		stop_pid "$pid"
		return 1
	fi
	if ! check_routes "$port" >"$out/$name.check" 2>&1; then
		fail "$name" "routes or keep-alive wrong: $(head -n 1 "$out/$name.check")"
		stop_pid "$pid"
		return 1
	fi
	idle=$(rss_kb "$pid")
	if ! holdconns "$port" "$name"; then
		fail "$name" "could not open $CONNS keep-alive connections (see $name.hold)"
		stop_pid "$HOLD"
		stop_pid "$pid"
		return 1
	fi
	conns=$(rss_kb "$pid")
	stop_pid "$HOLD"
	stop_pid "$pid"
	echo "$idle $conns" >"$out/$name.rss"
	return 0
}

# throughput NAME CMD PASS FIXED: REPS rounds of each configuration. Each run gets a fresh server
# (its own process, not reused across runs, so per-process state cannot carry over), warmed up for
# WARM_S seconds, then measured for MEAS_S seconds.
throughput() {
	local name=$1 cmd=$2 pass=$3 port pid rep cfg
	for rep in $(seq "$REPS"); do
		for cfg in $CFGS; do
			port=$(choose_port "$4")
			launch "$cmd" "$port" "$pass" "$out/$name.tp.$cfg.r$rep.log" ""
			pid=$LAST
			if ! wait_port "$port" "$pid"; then
				fail "$name" "server did not accept on port $port for $cfg run $rep (see $name.tp.$cfg.r$rep.log)"
				stop_pid "$pid"
				continue
			fi
			oha_run "$port" "$(cfg_conns "$cfg")" "$(cfg_ka "$cfg")" "$out/$name.warm.json" -z "${WARM_S}s"
			if ! alive "$pid"; then
				fail "$name" "server exited during warm-up of $cfg run $rep (see $name.tp.$cfg.r$rep.log)"
				continue
			fi
			oha_run "$port" "$(cfg_conns "$cfg")" "$(cfg_ka "$cfg")" "$out/$name.$cfg.r$rep.json" -z "${MEAS_S}s" ||
				fail "$name" "oha $cfg run $rep failed (see $name.$cfg.r$rep.json.err)"
			alive "$pid" || fail "$name" "server exited during $cfg run $rep (see $name.tp.$cfg.r$rep.log)"
			stop_pid "$pid"
		done
	done
	return 0
}

# syscall_run NAME CMD PASS FIXED SUFFIX WITH_LOAD: strace -c -f of the server; WITH_LOAD adds
# REQ_SYS keep-alive requests.
syscall_run() {
	local name=$1 cmd=$2 pass=$3 port spid
	port=$(choose_port "$4")
	launch "$cmd" "$port" "$pass" "$out/$name.$5.log" "$out/$name.$5.strace"
	spid=$LAST
	if ! wait_port "$port" "$spid"; then
		fail "$name" "traced server did not accept on port $port (see $name.$5.log)"
		stop_traced "$spid"
		return 1
	fi
	if [ "$6" = 1 ]; then
		oha_run "$port" "$CONNS" ka "$out/$name.s1.json" -n "$REQ_SYS" ||
			fail "$name" "oha under strace failed (see $name.s1.json.err)"
	fi
	stop_traced "$spid"
	return 0
}

# perfs NAME CMD PASS FIXED: perf stat over REQ_PERF requests, then perf record over another
# REQ_PERF, both after warm-up, on the same server.
perfs() {
	local name=$1 cmd=$2 pass=$3 port pid pstat prec
	port=$(choose_port "$4")
	launch "$cmd" "$port" "$pass" "$out/$name.perf.log" ""
	pid=$LAST
	if ! wait_port "$port" "$pid"; then
		fail "$name" "perf server did not accept on port $port (see $name.perf.log)"
		stop_pid "$pid"
		return 1
	fi
	oha_run "$port" "$CONNS" ka "$out/$name.warm.json" -z "${WARM_S}s"
	perf stat -x, -e instructions,cycles -p "$pid" -o "$out/$name.perfstat" 2>"$out/$name.perfstat.err" &
	pstat=$!
	sleep 0.5
	oha_run "$port" "$CONNS" ka "$out/$name.perf.json" -n "$REQ_PERF" ||
		fail "$name" "oha under perf stat failed (see $name.perf.json.err)"
	stop_perf "$pstat"
	perf record -F 999 -p "$pid" -o "$out/$name.perf.data" 2>"$out/$name.perfrec.log" &
	prec=$!
	sleep 0.5
	oha_run "$port" "$CONNS" ka "$out/$name.perfrec.json" -n "$REQ_PERF" ||
		fail "$name" "oha under perf record failed (see $name.perfrec.json.err)"
	stop_perf "$prec"
	perf report --stdio --no-children -i "$out/$name.perf.data" 2>/dev/null |
		grep -v '^#' | grep -v '^$' | head -n 40 >"$out/$name.perf.top"
	stop_pid "$pid"
	return 0
}

for i in "${!names[@]}"; do
	name=${names[$i]}
	cmd=${cmds[$i]}
	fixed=${fixeds[$i]}
	pass=1
	[ -n "$fixed" ] && pass=0
	rm -f "$out/$name".*
	echo "run.sh: $name: $cmd" >&2
	memory "$name" "$cmd" "$pass" "$fixed" || continue
	if wait_quiet; then
		cut -d' ' -f1 /proc/loadavg >"$out/$name.load"
		throughput "$name" "$cmd" "$pass" "$fixed" || continue
	else
		fail "$name" "one-minute load $(cut -d' ' -f1 /proc/loadavg), not under QUIET=$QUIET after $QUIET_WAIT s: throughput not measured"
	fi
	# Startup only, then startup plus the 10k keep-alive requests; the difference is the load.
	syscall_run "$name" "$cmd" "$pass" "$fixed" s0 0 || continue
	syscall_run "$name" "$cmd" "$pass" "$fixed" s1 1 || continue
	perfs "$name" "$cmd" "$pass" "$fixed" || continue
done

python3 "$HERE/measure.py" report "$out" "${names[@]}"
echo "" >&2
echo "run.sh: raw output in $out" >&2
