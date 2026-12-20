#!/bin/bash
# Build the archive for the data deposit of the 46 input arrays and check every hash.
# Usage: bash make-data-archive.sh DIR [OUT]
#   DIR  a directory holding the arrays at the paths listed in data-arrays.sha256
#        (the layout of the folder certificates/ of this repository)
#   OUT  the archive to write (default: cylinder-wake-hopf-bifurcation-data.tar)
# The archive holds data-arrays.sha256 and the 46 arrays under their listed paths,
# in sorted order with fixed owner, mode and time, so equal inputs give equal bytes.
# To use it, extract it in certificates/: tar -xf ARCHIVE -C certificates
set -euo pipefail
[ $# -ge 1 ] && [ $# -le 2 ] || { echo "usage: bash $0 DIR [OUT]" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
man=$here/data-arrays.sha256
dir=$(cd "$1" && pwd)
out=$(realpath -m "${2:-cylinder-wake-hopf-bifurcation-data.tar}")
[ ! -e "$out" ] || { echo "refusing to overwrite $out" >&2; exit 2; }
n=$(wc -l < "$man")
echo "checking $n arrays in $dir"
(cd "$dir" && sha256sum --strict --quiet -c "$man")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$man" "$tmp/data-arrays.sha256"
awk '{print $2}' "$man" | LC_ALL=C sort > "$tmp/list"
tar --create --file="$out" --format=gnu --mtime=@0 --owner=0 --group=0 --numeric-owner \
    --mode='u=rw,go=r' --dereference \
    -C "$tmp" data-arrays.sha256 -C "$dir" --verbatim-files-from --files-from="$tmp/list"
echo "checking the archive"
tar --extract --file="$out" \
    --to-command='printf "%s  %s\n" "$(sha256sum | cut -d" " -f1)" "$TAR_FILENAME"' > "$tmp/got"
grep -qxF "$(sha256sum < "$man" | cut -d' ' -f1)  data-arrays.sha256" "$tmp/got" \
    || { echo "manifest in archive differs" >&2; exit 1; }
grep -v '  data-arrays\.sha256$' "$tmp/got" | LC_ALL=C sort -k2 > "$tmp/got-arrays"
LC_ALL=C sort -k2 "$man" | diff - "$tmp/got-arrays" \
    || { echo "archive members differ from data-arrays.sha256" >&2; exit 1; }
echo "PASS $n arrays and the manifest; archive $(basename "$out")"
sha256sum "$out"
