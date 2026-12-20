#!/bin/sh
# Compiler, binary path. Use the same source with two compilers.
set -eu
sha256sum strip_direct.sh strip_direct.cpp
"$1" --version | head -1
"$1" -std=c++17 -Wall -Wextra -O2 -ffp-contract=off strip_direct.cpp -o "$2"
"$2"
