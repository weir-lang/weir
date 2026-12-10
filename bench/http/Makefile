# Builds the comparison servers that run.sh measures.
#   make -C bench/http            all of them
#   make -C bench/http uring      liburing server   -> uring/server
#   make -C bench/http tokio      tokio server      -> tokio/target/release/server
#   make -C bench/http axum       axum server       -> axum/target/release/server
#   make -C bench/http weir       weir servers      -> weir/bin/{evented,blocking} (build-weir.sh)
#
# CC defaults to cc. Under the kache wrapper, override with CC=/usr/bin/gcc if the wrapper
# interferes with the build.

CC ?= cc
CFLAGS ?= -O2 -Wall -Wextra

.PHONY: all uring tokio axum weir clean

all: uring tokio axum weir

uring: uring/server

uring/server: uring/server.c
	$(CC) $(CFLAGS) -o $@ $< -luring -lpthread

# ThinLTO across tokio and std, the comparator's strongest release build. Set in the environment
# because a config file's `[profile.release]` (this repository's sets `lto = false`) overrides the
# manifest's, and the environment overrides both.
tokio:
	RUSTC_WRAPPER= CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_INCREMENTAL=false \
		cargo build --offline --release --manifest-path tokio/Cargo.toml

# The same build as tokio's; `--locked` fetches axum's crates on the first build.
axum:
	RUSTC_WRAPPER= CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_INCREMENTAL=false \
		cargo build --locked --release --manifest-path axum/Cargo.toml

weir:
	./build-weir.sh

clean:
	rm -f uring/server
	rm -rf tokio/target axum/target weir/bin
