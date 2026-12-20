#!/bin/sh
# From this directory. Committed output in checks/{tables,constants}.log.
set -eu
python3 -B table_exact.py
python3 -B enclosed_constants.py
