#!/bin/bash
set -eu
case "$1" in
primal) bash runs/verified/mean.sh mean ;;
real) bash runs/verified/mean.sh meanincident --adj ;;
imag) bash runs/verified/mean.sh meanincident --imag ;;
*) exit 2 ;;
esac
