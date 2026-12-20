# Rebuild the two transverse samples. The log contains all output bounds.
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import tempfile,sys,subprocess
with tempfile.TemporaryDirectory(dir='../runs') as out:
    subprocess.run(['sh','cross.sh',out,'eb',sys.argv[1]],check=True)
