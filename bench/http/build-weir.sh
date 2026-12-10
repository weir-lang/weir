#!/usr/bin/env bash
# Builds the weir HTTP servers that run.sh measures, with their ports built in (serve_port in
# examples/http/{blocking,evented}.weir is 0, which reads the port from the command line).
#   bin/evented   examples/http/evented.weir on EVENTED_PORT (WEIR_DEVICE picks io_uring or epoll)
#   bin/blocking  examples/http/blocking.weir on BLOCKING_PORT
# EVENTED_WORKERS=N (default 2) builds bin/evented-wN instead of bin/evented: the evented server
# with N worker threads (std's `Evented(slots(), workers, atomic(false))`), for the 8-core configuration
# (README.md), by replacing evented.weir's `let workers = 2;`.
# The copies are built from a temp dir beside http.weir and port.weir, as tests/native.rs
# builds them.
# WEIR=path picks the weir binary (default target/release/weir).
set -euo pipefail

HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
WEIR=${WEIR:-$ROOT/target/release/weir}
EVENTED_PORT=${EVENTED_PORT:-18101}
BLOCKING_PORT=${BLOCKING_PORT:-18102}
EVENTED_WORKERS=${EVENTED_WORKERS:-2}

build() { # MAIN PORT BIN [WORKERS]
	local main=$1 port=$2 bin=$3 workers=${4:-} dir
	dir=$(mktemp -d)
	cp "$ROOT/examples/http/http.weir" "$ROOT/examples/http/port.weir" "$dir/"
	sed "s/let serve_port = 0;/let serve_port = $port;/" "$ROOT/examples/http/$main.weir" >"$dir/$main.weir"
	grep -q "let serve_port = $port;" "$dir/$main.weir" || {
		echo "build-weir.sh: $main.weir has no 'let serve_port = 0;' to replace" >&2
		exit 1
	}
	if [ -n "$workers" ]; then
		sed -i "s/let workers = 2;/let workers = $workers;/" "$dir/$main.weir"
		grep -q "let workers = $workers;" "$dir/$main.weir" || {
			echo "build-weir.sh: $main.weir has no 'let workers = 2;' to replace" >&2
			exit 1
		}
	fi
	mkdir -p "$HERE/weir/bin"
	"$WEIR" build -O -o "$HERE/weir/bin/$bin" "$dir/$main.weir"
	rm -rf "$dir"
}

if [ "$EVENTED_WORKERS" = 2 ]; then
	build evented "$EVENTED_PORT" evented
	build blocking "$BLOCKING_PORT" blocking
	echo "built $HERE/weir/bin/{evented (port $EVENTED_PORT), blocking (port $BLOCKING_PORT)}" >&2
else
	build evented "$EVENTED_PORT" "evented-w$EVENTED_WORKERS" "$EVENTED_WORKERS"
	echo "built $HERE/weir/bin/evented-w$EVENTED_WORKERS (port $EVENTED_PORT, $EVENTED_WORKERS workers)" >&2
fi
