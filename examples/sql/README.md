# The SQL that `sql` takes

`weir build -O examples/sql/main.weir -o sql`, then `./sql shop.db < script.sql`. It is SQLite's
language where it has a word of it, and prints what `sqlite3` prints. What it has:

- **Tables**: `CREATE TABLE [IF NOT EXISTS] t (column TYPE [PRIMARY KEY] [NOT NULL] [UNIQUE], …,
  PRIMARY KEY (…), UNIQUE (…))`, `CREATE [UNIQUE] INDEX [IF NOT EXISTS] i ON t (column [DESC], …)`,
  `DROP TABLE [IF EXISTS] t` and `DROP INDEX`.
- **Rows**: `INSERT INTO t [(columns)]` with `VALUES (…), …` or a `SELECT`, `UPDATE t SET … [WHERE …]`,
  `DELETE FROM t [WHERE …]`.
- **Queries**: `SELECT [DISTINCT] … FROM a [AS x] JOIN b ON … LEFT JOIN c ON … WHERE … GROUP BY …
  HAVING … ORDER BY … [DESC] LIMIT n OFFSET m`, of at most 60 tables.
- **Expressions**: `+ - * / %`, `||`, comparisons, `IS`, `LIKE`, `IN (list)`, `BETWEEN`, each with
  `NOT`, `CASE`, `AND`, `OR`; `abs coalesce length lower upper round substr`, and `min` and `max` of
  several values.
- **Aggregates**: `count sum avg min max`, each with `DISTINCT`.
- **The rest**: `BEGIN`, `COMMIT`, `ROLLBACK`, `EXPLAIN SELECT …`, `PRAGMA integrity_check`.

What it does not have: subqueries, `UNION`, `WITH`, views, triggers, foreign keys, `CHECK`, `DEFAULT`,
`ALTER TABLE`, `CAST`, `LIKE … ESCAPE`, `LIMIT a, b`, hexadecimal numbers, blobs and dates.

Where it differs from SQLite:

- A column is `INTEGER`, `REAL` or `TEXT` and takes nothing else, as SQLite's `STRICT` tables do. A
  number and a text are not compared or added: the statement is refused.
- An integer that overflows is an error, where SQLite goes on with a real.
- A real prints the fewest digits that read back as it.
- Beside `GROUP BY` or an aggregate, a column that is in neither is an error, not some row's value.
- A `HAVING` or a `WHERE` does not know the names that `AS` gives.
- A row's entry in an index, its columns and 8 bytes for the row, has at most 1006 bytes. A text in a
  table may be long.
- `ORDER BY` alone settles an order: without it the rows come as the plan finds them.

One program has a database open at a time, and another is told so at once. A transaction is held in
memory until it is committed. Every page has a checksum: a damaged one is an error, not wrong
rows. Copy a database when no program has it open: `shop.db` is then the whole of it.
Without a file the database is in memory, where it has room for 3900 pages of 4096 bytes.
