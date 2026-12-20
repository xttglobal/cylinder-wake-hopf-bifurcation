#!/bin/sh
# Preserve the recorded source digests of the child scripts.
set -eu
python3 -c 'import sys; sys.exit(0 if __debug__ else "Replay requires assertions enabled")'
case "${1##*/}" in
  python3)
    case "${2-}:${3-}" in
      -B:-*) echo 'Expected a Python script after -B' >&2; exit 1 ;;
      -B:*.py) ;;
      *) echo 'Expected python3 -B script.py' >&2; exit 1 ;;
    esac ;;
  sh) ;;
  *) echo 'Unsupported driver' >&2; exit 1 ;;
esac
exec "$@"
