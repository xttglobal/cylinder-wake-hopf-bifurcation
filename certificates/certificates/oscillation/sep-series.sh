#!/bin/bash
# Run the small meshes of one parity in sequence with one shared compilation.
set -euo pipefail
par=$1
group=$2
case "$par-$group" in
    e-full|o-full) cases=(2 3 12);;
    o-reduced) cases=(4 5 6 7 8 9 10 11);;
    e-reduced) cases=(5 6 7 8 9 10 11);;
    *) exit 2;;
esac
bash proof/jointbuild.sh cells element
for k in "${cases[@]}"; do
    case "$k" in
        2|3|12) p=7;;
        4) p=6;;
        *) p=5;;
    esac
    echo "checking $k$par at $p"
    log="proof/sep-$k$par.txt"
    bash proof/sep.sh "$k" "$par" "$p" > "$log"
    tail -n 6 "$log"
done
