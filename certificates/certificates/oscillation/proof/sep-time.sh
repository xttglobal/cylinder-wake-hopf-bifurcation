#!/bin/bash
set -euo pipefail
source "$(dirname "$0")"/env.sh
LD_PRELOAD=$PWD/runs/shim.so python3 -u - <<'PY'
import separation as s,cells
for k,p in [(1,7),(2,6),(3,5),(11,4),(12,5)]:
    F,C,om,A,T=cells.get(k,p,'e')
    g=s.joint.graph.Tree(F,C)
    g.run()
    n,d,_=s.np.array(g.dims).T
    print('max n*k',max(n*d),'peak estimate GiB',1+g.peak*16/2**30+max(n*d)*160/2**30)
PY
