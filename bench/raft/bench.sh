#!/usr/bin/env bash
# redis-benchmark against examples/raft natively (from the repository root):
#   bench/raft/bench.sh [--uring]
# Three targets, each with `redis-benchmark -t set,get -n $N -q`, plain and pipelined (-P 16):
#   1. one node alone (a cluster of size 1: every write synced once before its reply),
#   2. the leader of the 3-node cluster of cluster.sh (a write synced on the leader and a
#      follower before its reply; a read confirmed by a heartbeat round, ReadIndex),
#   3. the reference, redis-server with every write fsynced before its reply:
#      `redis-server --port 6400 --save '' --appendonly yes --appendfsync always`.
# N defaults to 100000; WEIR to the release build; RAFT_CLIENT_PORT (6379) and RAFT_PEER_PORT
# (7379) are the nodes' base ports, as in cluster.sh. Data in $TMPDIR/raft-bench.
set -u
here=$(dirname "$0")
WEIR=${WEIR:-$PWD/target/release/weir}
export WEIR
N=${N:-100000}
ROOT=${TMPDIR:-/tmp}/raft-bench
uring=${1:-}
mkdir -p "$ROOT"
export RAFT_CLIENT_PORT=${RAFT_CLIENT_PORT:-6379}
export RAFT_PEER_PORT=${RAFT_PEER_PORT:-7379}

run() {
  echo "### $1 (port $2)"
  redis-benchmark -p "$2" -t set,get -n "$N" -q
  echo "### $1, pipelined -P 16 (port $2)"
  redis-benchmark -p "$2" -t set,get -n "$N" -P 16 -q
}

wait_pong() {
  for t in $(seq 100); do
    [ "$(timeout 1 redis-cli -p "$1" PING 2>/dev/null)" = PONG ] && return 0
    sleep 0.1
  done
  echo "no PONG on $1" >&2
  return 1
}

# 1. One node alone.
src=examples/raft/threads.weir
[ "$uring" = --uring ] && src=examples/raft/io_uring.weir
"$WEIR" build -O "$src" -o "$ROOT/raftd" || exit 1
rm -rf "$ROOT/single"
(cd "$ROOT" && exec ./raftd 0 1 single >single.log 2>&1) &
single=$!
wait_pong "$RAFT_CLIENT_PORT" && sleep 1 && run "one node" "$RAFT_CLIENT_PORT"
kill -9 "$single" 2>/dev/null
wait "$single" 2>/dev/null

# 2. The 3-node cluster's leader, on fresh data.
rm -rf "${TMPDIR:-/tmp}/raft-cluster"
RAFTD=$ROOT/raftd "$here/cluster.sh" start $uring || exit 1
leader=$("$here/cluster.sh" leader) && run "3-node cluster, leader $leader" $((RAFT_CLIENT_PORT + leader))
"$here/cluster.sh" stop

# 3. The reference.
rm -rf "$ROOT/redis"
mkdir -p "$ROOT/redis"
redis-server --port 6400 --save '' --appendonly yes --appendfsync always --dir "$ROOT/redis" \
  >"$ROOT/redis.log" 2>&1 &
redis=$!
wait_pong 6400 && run "redis-server --appendfsync always" 6400
kill "$redis" 2>/dev/null
wait "$redis" 2>/dev/null
