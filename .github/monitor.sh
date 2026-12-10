#!/usr/bin/env bash
# Runs "$@" and prints one line of the runner's memory, root disk and three largest processes
# every 60 s and at the end; exits with the command's status. A runner killed for want of memory
# or disk keeps no log of its job, only what the live view showed, so these lines are the
# evidence of what filled it.
set -u
snap() {
    local mem disk top
    mem=$(free -m | awk 'NR==2{printf "%d/%d MiB used", $3, $2}')
    disk=$(df -h / | awk 'NR==2{printf "%s used, %s free", $3, $4}')
    top=$(ps -eo rss=,comm= --sort=-rss | head -3 | awk '{printf " %s %d MiB;", $2, $1/1024}')
    echo "resources $(date -u +%H:%M:%S): mem $mem; disk $disk;$top"
}
snap
(while sleep 60; do snap; done) &
monitor=$!
rc=0
"$@" || rc=$?
kill "$monitor" 2>/dev/null
snap
exit "$rc"
