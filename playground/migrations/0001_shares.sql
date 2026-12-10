-- Shared programs (playground/api.js): `body` a program's files as deflated JSON, `hash` its
-- SHA-256 in base64url, `id` the prefix of `hash` its link names. A row is never changed or deleted.
CREATE TABLE shares (
  id TEXT PRIMARY KEY,
  hash TEXT NOT NULL,
  body BLOB NOT NULL,
  created INTEGER NOT NULL DEFAULT (unixepoch())
) STRICT;
