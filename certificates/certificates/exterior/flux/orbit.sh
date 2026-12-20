#!/bin/sh
# Neighboring charts overlap at a fixed radius. Inputs dir/build/index.
set -eu
a=$(python3 -c 'import sys;print(.5*int(sys.argv[1]))' "$3")
b=$(python3 -c 'import sys;print(.35*int(sys.argv[1]))' "$3")
echo First "$a"
sh wake.sh "$1" "$2" 10 "$a" .2501 60:all
echo Second "$b"
sh wake.sh "$1" "$2" 10 "$b" .1751 1600:all
echo BOTH OK
