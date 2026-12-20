"""From the folder that holds verified/, run python3 -I -B verified/controls.py after verify.py."""
from pathlib import Path
import os
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __debug__ or not sys.flags.isolated or not sys.dont_write_bytecode:
    raise SystemExit('use python3 -I -B verified/controls.py with assertions')

def reject(work,reason,command,**kw):
    p=subprocess.run([sys.executable,'-I','-B',*command],cwd=work,
                     text=True,capture_output=True,**kw)
    assert p.returncode and reason in p.stderr,(p.returncode,p.stderr)
    assert 'PASS Theorem A' not in p.stdout
    print('Rejected',reason)

def main():
    v=Path('verified')
    script=v/'verify.py'
    index=v/'PINS.sha256'
    energy=Path('certificates/linear/runs/verified/even.txt')
    flux=Path('certificates/exterior/flux')
    chart=flux/'proof/chart-126.txt'
    osc=Path('certificates/oscillation')
    even=osc/'proof/sep-1e.txt'
    base=v/'base/base.cpp'
    files=[Path(row.split('  ',1)[1]) for row in index.read_text().splitlines()]
    assert {energy,chart,even,base}<=set(files)
    with TemporaryDirectory(dir=v,prefix='controls-') as wd:
        root=Path(wd).resolve()
        for src in files+[index,script]:
            dst=root/src
            dst.parent.mkdir(exist_ok=True,parents=True)
            if src in (energy,index,chart,script,even,base) or src.parent==flux/'proof':
                shutil.copyfile(src,dst)
            else:
                dst.symlink_to(src.resolve())
        reject(root,'enable assertions',[script],env=dict(os.environ,PYTHONOPTIMIZE='1'))
        (root/index).write_bytes(index.read_bytes()[:-1])
        reject(root,'proof manifest does not match verifier',[script])
        shutil.copyfile(index,root/index)
        (root/energy).write_bytes(energy.read_bytes().replace(b'76504',b'76503'))
        reject(root,str(energy),[script])
        assert chart.read_text().endswith('BOTH OK\n')
        (root/chart).write_text(chart.read_text().removesuffix('BOTH OK\n'))
        # Run the actual collection predicate without the global hash test.
        reject(root/flux,'rows[-1]',['-c',
            'import sys; sys.path.insert(0,"."); import gather_charts; gather_charts.records("circles")'])
        # The even first harmonic must have exactly one exception. Use
        # the rotation reader directly so the input digest cannot mask a
        # failure of its dimension or mesh predicates.
        cmd=['-c','import sys; sys.path[:0]=["tools","proof"]; import rotate; rotate.finish(1,"e")']
        env=dict(os.environ,OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1')
        for old,new,reason in [(' q 1 upper ',' q 0 upper ','int(q)=='),
                               ('leaf 23200 ','leaf 23199 ',"capture('leaf')")]:
            original=even.read_text()
            assert original.count(old)==1
            (root/even).write_text(original.replace(old,new))
            reject(root/osc,reason,cmd,env=env)
        # The cell remainder constant is the projection constant M'(m). Put the
        # constrained eigenvalue M(2) back into MUP; the exact certificate replayed
        # by rotate.poincare() must reject it (Section 14.1 of the paper).
        fem=osc/'tools/fem.py'
        text=fem.read_text()
        assert text.count('80.762914')==1
        (root/fem).unlink()
        (root/fem).write_text(text.replace('80.762914','87.862614'))
        reject(root/osc,'Fraction(float(fem.Cells.MUP[m]))',['-c',
            'import sys; sys.path[:0]=["tools","proof"]; import rotate; rotate.poincare()'],env=env)
        (root/fem).unlink()
        (root/fem).symlink_to(fem.resolve())
        # Restore exactly the old last-step charge. Bypass the manifest
        # so rejection must come from the independent rational comparison.
        old='carry=add(carry,1)/S;'
        repaired='carry=add(carry/S,carry%S!=0);'
        assert base.read_text().count(repaired)==1
        (root/base).write_text(base.read_text().replace(repaired,old))
        result=subprocess.run(['bash','verified/base/derivcheck.sh'],cwd=root,
                              capture_output=True,text=True,env=env)
        assert result.returncode and 'PASS exact derivative enclosures' not in result.stdout
        assert "AssertionError: ('coefficient outside charge', (72, 9, 0, 3, 0, 0, 3, 6), 5716273306000991, 1)" in result.stderr,result.stderr
        print('Rejected prior derivative charge at strip 72 span 9 by rational comparison')
    print('PASS assertion, manifest, count, chart, codimension, leaf, Poincare constant and derivative controls')

if __name__=='__main__':
    main()
