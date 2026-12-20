#!/bin/bash
set -euo pipefail
source "$(dirname "$0")"/env.sh
LD_PRELOAD=$PWD/runs/shim.so python3 - <<'PY'
import separation as s, numpy as np, cells, joint
F,C,om,A,T=cells.get(4,4,'e')
S=s.Sweep(F,C,om,A,T,False)
N=joint.Sweep(F,C,om*1j,.2,.15)
for e in [0,100,850,2000,4400,4959,*[j for j in range(F.nx*F.nt) if C.el[j] and j not in C.pc][:5]]:
 if e not in C.pc:
  M,N0=map(lambda w:joint.complete(w.element(e)),(S,N))
  d=np.sqrt(np.diag(N0).real)
  E=(M-N0)/np.outer(d,d)
  r,k=np.unravel_index(abs(E).argmax(),E.shape)
  print(e,M.shape,r,k,'error',E[r,k],'diagonal',abs(np.diag(E)).max(),np.linalg.eigvalsh(E)[[0,-1]])
PY
