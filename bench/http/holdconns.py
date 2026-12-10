#!/usr/bin/env python3
"""Opens N keep-alive connections to 127.0.0.1:PORT, gets one `/` reply on each, prints `ready N`
and holds them open until killed. Armed with alarm(300) so it cannot outlive a failed run."""

import signal
import socket
import sys

port, n = int(sys.argv[1]), int(sys.argv[2])
signal.alarm(300)

REQUEST = b"GET / HTTP/1.1\r\nHost: 127.0.0.1\r\n\r\n"
BODY = b"hello, weir\n"

socks = []
for _ in range(n):
    s = socket.create_connection(("127.0.0.1", port), timeout=10)
    s.sendall(REQUEST)
    buf = b""
    while not buf.endswith(BODY):
        chunk = s.recv(4096)
        if not chunk:
            sys.exit("holdconns: server closed a keep-alive connection")
        buf += chunk
    socks.append(s)

print("ready", len(socks), flush=True)
signal.pause()
