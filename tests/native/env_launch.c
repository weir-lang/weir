/* Decision 11701: `env_launch <entry> <prog> [args...]` runs `prog` with an environment holding,
 * between well-formed variables, entries no variable can be (no `=` after the first byte, and an
 * empty one), then `<entry>` and `WEIR_RT=--report`. */
#include <stdio.h>
#include <unistd.h>

int main(int argc, char **argv) {
  if (argc < 3) return 2;
  char *envp[] = {"A=1", "NOEQ", "=x", "B==2", "", "C=", argv[1], "WEIR_RT=--report", NULL};
  execve(argv[2], argv + 2, envp);
  perror("execve");
  return 127;
}
