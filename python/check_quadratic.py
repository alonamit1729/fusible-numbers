"""Run fresh test drivers against the Lean programs. The original corpus and
BFS are reused. Use tiny fractional shifts for very large exact searches."""
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from check_generate import inputs, check, tests

def run(driver,content,stdin):
    with TemporaryDirectory() as d:
        f=Path(d)/(driver+'.lean')
        f.write_text(content)
        return subprocess.run(['lake','env','lean','--run',str(f)],input=stdin,
            text=True,stdout=subprocess.PIPE,check=True).stdout.splitlines()

g=Path('Generate.lean').read_text().replace('import Results.Trim','import Results.Adaptive').replace('(code t)','(adaptive t)')
lines=run('AdaptiveDriver',g,inputs)
check(lines)
for (a,b,ok),line in zip(tests,lines):
    if ok:
        from fractions import Fraction
        x=Fraction(a,b)
        k=x.denominator.bit_length()-1
        assert k<=32
        r=0 if k<=1 else 1 if k<=3 else 2 if k<=10 else 3
        assert len(line.split())-1<=2*int(x)+2+k*(2*(r+1)+k)+k*(k+1)//2
print('Quadratic bounds passed for the entire test corpus.')
z=run('Threshold','''import Results.FirstHole
def main : IO Unit := do
  for k in [:65] do
    IO.println (toString (ENX.Mesh.start k))
''','')
assert list(map(int,z))==[0]*2+[1]*2+[2]*7+[3]*54
print('Saturation for k = 0 through 64:',z[:12],'then constant 3 through 64')
with TemporaryDirectory() as d:
    f=Path(d)/'DirectDriver.lean'
    f.write_text(Path('PackedExamples.lean').read_text().replace('import Results.Certificates',
      'import Results.Tight').replace('match packed x','match tight x'))
    test=Path(__file__).with_name('check_packed.py').read_text().replace('PackedExamples.lean',str(f)).replace(
      'range(16)','[0,8]')
    exec(compile(test,'direct_bfs','exec'),{})
