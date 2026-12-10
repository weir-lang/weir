#!/usr/bin/env bash
# A 3-node cluster of examples/raft on loopback, natively (from the repository root):
#   bench/raft/cluster.sh start [--uring]   build with `weir build -O` and start nodes 0..2
#   bench/raft/cluster.sh stop              kill every node
#   bench/raft/cluster.sh leader            print the leader's id
#   bench/raft/cluster.sh kill-leader       kill -9 the leader
#   bench/raft/cluster.sh restart <id>      start node <id> again on its data
# Node i serves RESP on 6379 + i and peers on 7379 + i (RAFT_CLIENT_PORT and RAFT_PEER_PORT move
# the bases, for a host whose own redis-server holds 6379); its data, log and pid live in
# $TMPDIR/raft-cluster (WEIR defaults to the release build; SIZE to 3).
set -u
WEIR=${WEIR:-$PWD/target/release/weir}
ROOT=${TMPDIR:-/tmp}/raft-cluster
SIZE=${SIZE:-3}
BIN=$ROOT/raftd
export RAFT_CLIENT_PORT=${RAFT_CLIENT_PORT:-6379}
export RAFT_PEER_PORT=${RAFT_PEER_PORT:-7379}

port() { echo $((RAFT_CLIENT_PORT + $1)); }

# Starts node $1 in the background, its data in $ROOT/node$1.
start_node() {
  (cd "$ROOT" && exec ./raftd "$1" "$SIZE" "node$1" >>"node$1.log" 2>&1) &
  echo $! >"$ROOT/node$1.pid"
}

# Whether node $1 answers as the leader: a read is answered only there (a follower says MOVED).
is_leader() {
  local r
  r=$(timeout 2 redis-cli -p "$(port "$1")" GET __leader_probe 2>&1) || return 1
  case "$r" in
    MOVED* | ERR* | CLUSTERDOWN* | TRYAGAIN* | *Error* | *error* | *refused* | *Could*) return 1 ;;
  esac
  return 0
}

# The leader's id, waiting up to 10 s for one.
leader() {
  local t i
  for t in $(seq 100); do
    for i in $(seq 0 $((SIZE - 1))); do
      if is_leader "$i"; then
        echo "$i"
        return 0
      fi
    done
    sleep 0.1
  done
  echo "no leader" >&2
  return 1
}

stop_node() {
  local f=$ROOT/node$1.pid
  if [ -f "$f" ]; then
    kill -9 "$(cat "$f")" 2>/dev/null
    rm -f "$f"
  fi
}

case "${1:-}" in
  start)
    mkdir -p "$ROOT"
    src=examples/raft/threads.weir
    [ "${2:-}" = --uring ] && src=examples/raft/io_uring.weir
    # RAFTD names a binary already built (bench.sh's), else this builds one.
    if [ -n "${RAFTD:-}" ]; then cp "$RAFTD" "$BIN"; else "$WEIR" build -O "$src" -o "$BIN" || exit 1; fi
    for i in $(seq 0 $((SIZE - 1))); do start_node "$i"; done
    for t in $(seq 100); do
      [ "$(timeout 1 redis-cli -p "$(port 0)" PING 2>/dev/null)" = PONG ] && break
      sleep 0.1
    done
    echo "leader: $(leader)"
    ;;
  stop)
    for i in $(seq 0 $((SIZE - 1))); do stop_node "$i"; done
    ;;
  leader)
    leader
    ;;
  kill-leader)
    l=$(leader) || exit 1
    stop_node "$l"
    echo "killed node $l"
    ;;
  restart)
    [ -n "${2:-}" ] || { echo "restart <id>" >&2; exit 2; }
    stop_node "$2"
    start_node "$2"
    ;;
  *)
    sed -n '2,11p' "$0" >&2
    exit 2
    ;;
esac
