#!/bin/bash
# FramesLean: list the warnings of a `lake build` log as exact counts per (file, message).
#   W <file> <message>: a line "warning: <file>:<line>:<col>: <message>" (line and column dropped);
#   L - <line>:         any other line that contains "warning:" (for example a linter hint), verbatim.
# Output: one line per distinct key, "count<TAB>kind<TAB>file<TAB>message", sorted (LC_ALL=C).
#   bash ci/warnings_of.sh BUILD_LOG
set -euo pipefail
LOG=$1
{
  grep -E '^warning: ' "$LOG" | sed -E 's/\r$//; s/^warning: ([^:]+):[0-9]+:[0-9]+: /W\t\1\t/' || true
  grep 'warning:' "$LOG" | grep -vE '^warning: ' | sed -E 's/\r$//; s/^/L\t-\t/' || true
} | LC_ALL=C sort | LC_ALL=C uniq -c | sed -E 's/^ *([0-9]+) /\1\t/'
