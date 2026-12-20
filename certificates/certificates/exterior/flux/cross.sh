#!/bin/sh
set -eu
a=$(python3 -c 'import sys;print(.4*int(sys.argv[1]))' "$3")
b=$(python3 -c 'import sys;print(.25*int(sys.argv[1]))' "$3")
echo First "$a"
sh wake.sh "$1" "$2" 10 "$a" .2001 800:cross
echo Second "$b"
sh wake.sh "$1" "$2" 10 "$b" .1251 4800:cross
echo BOTH OK
