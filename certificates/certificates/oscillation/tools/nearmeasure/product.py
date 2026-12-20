"""Reuse the primal common mesh with the shared inputs under runs/."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys
import mean

def local(name):
    import hashlib
    f = mean.Path('runs',name+'.npz')
    assert hashlib.sha256(f.read_bytes()).hexdigest()==mean.FILES[name]
    return f

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    mean.pinned = local
    mean.pack(False,sys.stdout.buffer,0,int(sys.argv[1]) if len(sys.argv)>1 else 1)
