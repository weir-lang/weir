/*
 * Minimal HTTP/1.1 responder over io_uring (liburing): the C comparison server of bench/http.
 * Same routes, framing and keep-alive rules as ../tokio/src/main.rs (see ../README.md).
 *
 * Usage: server [-t THREADS] PORT
 *   THREADS = 1 (default): one ring and one listener on 127.0.0.1:PORT.
 *   THREADS > 1: one ring and one SO_REUSEPORT listener per thread, all on PORT.
 */
#define _GNU_SOURCE
#include <errno.h>
#include <liburing.h>
#include <netinet/in.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/socket.h>
#include <unistd.h>

#define REQ_MAX 1024   /* request-head bytes one connection may buffer (tokio: REQ_MAX) */
#define OUT_MAX 4352   /* the reply buffer each connection reuses (tokio: OUT_MAX) */
#define LEN_MAX 4096   /* largest /len/ body; a larger n gets 404 (tokio: LEN_MAX) */
#define LEN_DIGITS 5   /* digits accepted after /len/ (tokio: LEN_DIGITS) */
#define QUEUE_DEPTH 1024
#define BACKLOG 1024   /* as tokio's TcpListener::bind */

/* user_data is a connection pointer (16-byte aligned, so its low 3 bits are free) plus an op tag,
 * or OP_ACCEPT alone. Each connection has at most one operation in flight. */
#define OP_ACCEPT 1ULL
#define OP_RECV 2ULL
#define OP_SEND 3ULL
#define OP_MASK 7ULL

struct worker {
	struct io_uring ring;
	int lfd;
};

struct conn {
	int fd;
	size_t len;      /* bytes buffered in rbuf */
	char rbuf[REQ_MAX];
	char out[OUT_MAX]; /* reply being sent: out[out_off, out_len) */
	size_t out_len, out_off;
	int close_after;
};

static void die(const char *what)
{
	perror(what);
	exit(1);
}

static struct io_uring_sqe *get_sqe(struct worker *w)
{
	struct io_uring_sqe *sqe = io_uring_get_sqe(&w->ring);

	if (!sqe) {
		io_uring_submit(&w->ring);
		sqe = io_uring_get_sqe(&w->ring);
	}
	if (!sqe) {
		fprintf(stderr, "server: submission queue full\n");
		exit(1);
	}
	return sqe;
}

static void submit_accept(struct worker *w)
{
	struct io_uring_sqe *sqe = get_sqe(w);

	io_uring_prep_accept(sqe, w->lfd, NULL, NULL, SOCK_CLOEXEC);
	io_uring_sqe_set_data64(sqe, OP_ACCEPT);
}

static void submit_recv(struct worker *w, struct conn *c)
{
	struct io_uring_sqe *sqe = get_sqe(w);

	io_uring_prep_recv(sqe, c->fd, c->rbuf + c->len, REQ_MAX - c->len, 0);
	io_uring_sqe_set_data64(sqe, (uint64_t)(uintptr_t)c | OP_RECV);
}

static void submit_send(struct worker *w, struct conn *c)
{
	struct io_uring_sqe *sqe = get_sqe(w);

	io_uring_prep_send(sqe, c->fd, c->out + c->out_off, c->out_len - c->out_off, MSG_NOSIGNAL);
	io_uring_sqe_set_data64(sqe, (uint64_t)(uintptr_t)c | OP_SEND);
}

static void close_conn(struct conn *c)
{
	close(c->fd);
	free(c);
}

/* Index just past the first CRLFCRLF in buf[0, len), or 0 when there is none. */
static size_t head_end(const char *buf, size_t len)
{
	for (size_t i = 0; i + 4 <= len; i++)
		if (buf[i] == '\r' && buf[i + 1] == '\n' && buf[i + 2] == '\r' && buf[i + 3] == '\n')
			return i + 4;
	return 0;
}

/* Next line of [*p, stop) (split at '\n', a trailing '\r' removed); false when none is left. */
static int next_line(const char **p, const char *stop, const char **line, size_t *n)
{
	if (*p > stop)
		return 0;
	const char *nl = *p < stop ? memchr(*p, '\n', (size_t)(stop - *p)) : NULL;
	const char *e = nl ? nl : stop;

	*line = *p;
	*n = (size_t)(e - *p);
	if (*n && (*line)[*n - 1] == '\r')
		(*n)--;
	*p = nl ? nl + 1 : stop + 1;
	return 1;
}

#define CONN_CLOSE "Connection: close\r\n"
#define CONN_KEEP "Connection: keep-alive\r\n"

/* Writes a whole reply into c->out; body NULL means blen bytes of 'x'. conn is the Connection
 * header line ("" for none). */
static void set_reply(struct conn *c, const char *status, size_t blen, const char *body,
		      const char *conn, int close_it)
{
	int h = snprintf(c->out, OUT_MAX, "HTTP/1.1 %s\r\nContent-Length: %zu\r\n%s\r\n", status,
			 blen, conn);

	if (h < 0 || (size_t)h + blen > OUT_MAX) {
		fprintf(stderr, "server: reply over OUT_MAX\n");
		exit(1);
	}
	if (body)
		memcpy(c->out + h, body, blen);
	else
		memset(c->out + h, 'x', blen);
	c->out_len = (size_t)h + blen;
	c->out_off = 0;
	c->close_after = close_it;
}

#define REPLY(c, status, body, conn, close_it) \
	set_reply((c), (status), sizeof(body) - 1, (body), (conn), (close_it))

static void bad_request(struct conn *c)
{
	REPLY(c, "400 Bad Request", "bad request\n", CONN_CLOSE, 1);
}

/* Answers the request head buf[0, end) (end is past its CRLFCRLF). */
static void respond(struct conn *c, const char *buf, size_t end)
{
	const char *stop = buf + end - 4, *p = buf, *line, *target, *version;
	size_t n, tlen;
	int has_close = 0, has_keepalive = 0, close_it, http10;
	const char *conn;

	/* Request line: METHOD SP TARGET SP VERSION, TARGET starting with '/'. */
	if (!next_line(&p, stop, &line, &n)) {
		bad_request(c);
		return;
	}
	const char *s1 = memchr(line, ' ', n);
	const char *s2 = s1 ? memchr(s1 + 1, ' ', (size_t)(line + n - (s1 + 1))) : NULL;

	if (!(s1 && s2 && s1 > line && s2 > s1 + 1 && s1[1] == '/' && s2 + 1 < line + n)) {
		bad_request(c);
		return;
	}
	target = s1 + 1;
	tlen = (size_t)(s2 - target);
	version = s2 + 1;
	http10 = line + n - version == 8 && memcmp(version, "HTTP/1.0", 8) == 0;

	/* HTTP/1.0 closes unless the client asks for keep-alive; HTTP/1.1 keeps alive unless the
	 * client asks for close. A Connection value is a comma-separated list of options, each
	 * matched exactly after OWS, in any case (RFC 9110 §7.6.1). */
	while (next_line(&p, stop, &line, &n)) {
		const char *colon = memchr(line, ':', n);

		if (!colon || (size_t)(colon - line) != 10 || strncasecmp(line, "connection", 10) != 0)
			continue;
		const char *v = colon + 1, *end = line + n;

		while (v <= end) {
			const char *comma = memchr(v, ',', (size_t)(end - v));
			const char *ve = comma ? comma : end, *next = ve + 1;

			while (v < ve && (*v == ' ' || *v == '\t'))
				v++;
			while (ve > v && (ve[-1] == ' ' || ve[-1] == '\t'))
				ve--;
			if (ve - v == 5 && strncasecmp(v, "close", 5) == 0)
				has_close = 1;
			else if (ve - v == 10 && strncasecmp(v, "keep-alive", 10) == 0)
				has_keepalive = 1;
			v = next;
		}
	}
	close_it = has_close || (http10 && !has_keepalive);
	conn = close_it ? CONN_CLOSE : http10 ? CONN_KEEP : "";

	if (tlen == 1) {
		REPLY(c, "200 OK", "hello, weir\n", conn, close_it);
		return;
	}
	if (tlen > 5 && memcmp(target, "/len/", 5) == 0) {
		size_t d = tlen - 5, v = 0;
		int digits = d >= 1 && d <= LEN_DIGITS;

		for (size_t i = 0; digits && i < d; i++) {
			char ch = target[5 + i];

			if (ch < '0' || ch > '9')
				digits = 0;
			else
				v = v * 10 + (size_t)(ch - '0');
		}
		if (digits && v <= LEN_MAX) {
			set_reply(c, "200 OK", v, NULL, conn, close_it);
			return;
		}
	}
	REPLY(c, "404 Not Found", "not found\n", conn, close_it);
}

/* Answers the next buffered request, or re-arms the receive when the request is incomplete. */
static void process(struct worker *w, struct conn *c)
{
	size_t end = head_end(c->rbuf, c->len);

	if (!end) {
		if (c->len == REQ_MAX) {
			bad_request(c);
			submit_send(w, c);
		} else {
			submit_recv(w, c);
		}
		return;
	}
	respond(c, c->rbuf, end);
	memmove(c->rbuf, c->rbuf + end, c->len - end);
	c->len -= end;
	submit_send(w, c);
}

static void on_accept(struct worker *w, int res)
{
	submit_accept(w);
	if (res < 0) {
		if (res == -EINTR || res == -ECONNABORTED)
			return;
		fprintf(stderr, "accept: %s\n", strerror(-res));
		exit(1);
	}
	struct conn *c = calloc(1, sizeof *c);

	if (!c)
		die("calloc");
	c->fd = res;
	submit_recv(w, c);
}

static void on_recv(struct worker *w, struct conn *c, int res)
{
	if (res == -EINTR || res == -EAGAIN) {
		submit_recv(w, c);
		return;
	}
	if (res <= 0) {
		close_conn(c);
		return;
	}
	c->len += (size_t)res;
	process(w, c);
}

static void on_send(struct worker *w, struct conn *c, int res)
{
	if (res == -EINTR || res == -EAGAIN) {
		submit_send(w, c);
		return;
	}
	if (res <= 0) {
		close_conn(c);
		return;
	}
	c->out_off += (size_t)res;
	if (c->out_off < c->out_len) {
		submit_send(w, c);
		return;
	}
	if (c->close_after) {
		close_conn(c);
		return;
	}
	process(w, c);
}

static void on_cqe(struct worker *w, const struct io_uring_cqe *cqe)
{
	uint64_t ud = cqe->user_data;

	if (ud == OP_ACCEPT) {
		on_accept(w, cqe->res);
		return;
	}
	struct conn *c = (struct conn *)(uintptr_t)(ud & ~OP_MASK);

	if ((ud & OP_MASK) == OP_RECV)
		on_recv(w, c, cqe->res);
	else
		on_send(w, c, cqe->res);
}

static void *run(void *arg)
{
	struct worker *w = arg;
	struct io_uring_cqe *cqe;
	unsigned head, n;

	submit_accept(w);
	for (;;) {
		int r = io_uring_submit_and_wait(&w->ring, 1);

		if (r < 0) {
			if (r == -EINTR)
				continue;
			fprintf(stderr, "io_uring_submit_and_wait: %s\n", strerror(-r));
			exit(1);
		}
		n = 0;
		io_uring_for_each_cqe(&w->ring, head, cqe) {
			on_cqe(w, cqe);
			n++;
		}
		io_uring_cq_advance(&w->ring, n);
	}
	return NULL;
}

static int listener(int port, int reuseport)
{
	int fd = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
	int one = 1;
	struct sockaddr_in a;

	if (fd < 0)
		die("socket");
	if (setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one) < 0)
		die("setsockopt SO_REUSEADDR");
	if (reuseport && setsockopt(fd, SOL_SOCKET, SO_REUSEPORT, &one, sizeof one) < 0)
		die("setsockopt SO_REUSEPORT");
	memset(&a, 0, sizeof a);
	a.sin_family = AF_INET;
	a.sin_port = htons((uint16_t)port);
	a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
	if (bind(fd, (struct sockaddr *)&a, sizeof a) < 0)
		die("bind");
	if (listen(fd, BACKLOG) < 0)
		die("listen");
	return fd;
}

int main(int argc, char **argv)
{
	int threads = 1, ai = 1, port;
	struct worker *ws;
	pthread_t *tids;

	if (argc == 4 && strcmp(argv[1], "-t") == 0) {
		threads = atoi(argv[2]);
		ai = 3;
	}
	if (argc != ai + 1 || threads < 1) {
		fprintf(stderr, "usage: %s [-t THREADS] PORT\n", argv[0]);
		return 2;
	}
	port = atoi(argv[ai]);
	if (port < 1 || port > 65535) {
		fprintf(stderr, "server: bad port %s\n", argv[ai]);
		return 2;
	}

	ws = calloc((size_t)threads, sizeof *ws);
	tids = calloc((size_t)threads, sizeof *tids);
	if (!ws || !tids)
		die("calloc");
	for (int i = 0; i < threads; i++) {
		ws[i].lfd = listener(port, threads > 1);
		if (io_uring_queue_init(QUEUE_DEPTH, &ws[i].ring, 0) < 0)
			die("io_uring_queue_init");
	}
	for (int i = 1; i < threads; i++)
		if (pthread_create(&tids[i], NULL, run, &ws[i]) != 0)
			die("pthread_create");
	run(&ws[0]);
	return 0;
}
