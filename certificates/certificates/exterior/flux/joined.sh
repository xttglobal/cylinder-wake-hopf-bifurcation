#!/bin/sh
# First argument is the log, the remaining arguments are those of central.sh.
# Echo it as well so that forward runs need no copy of temporary products.
set -eu
test "$#" = 10
log="$1"
shift
sha256sum joined.sh cover.py
if ! sh central.sh "$@" > "$log"; then
    cat "$log"
    exit 1
fi
cat "$log"
python3 -I cover.py "$1" "$log"
