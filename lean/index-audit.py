"""Check the audit transcript against Audit.lean. Emit searchable UTF-8 TSV.
This indexes the evidence and does not replace either proof checker."""
from pathlib import Path
from collections import Counter
import re
src = Path('Audit.lean').read_text().splitlines()
log = Path('verification.txt').read_text().splitlines()
names = [(line.split()[2],i) for i,line in enumerate(src,1) if line.startswith('#print axioms ')]
assert len(names)==len(dict(names))==1011
found = {}
for i,line in enumerate(log,1):
    m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",line)
    if not m: continue
    key,deps=m.groups()
    assert key not in found
    found[key]=(i,deps or 'none')
assert set(found)==set(dict(names))
counts=Counter(a for i,a in found.values())
assert counts=={'none':13,'propext':24,'propext, Quot.sound':69,'propext, Classical.choice, Quot.sound':905}
assert 'Pilot.conjecture71 : Pilot.Conjecture71' in log
assert 'ENX.every_fusible_is_meek : ENX.Statement' in log
assert log[-1]=='Audit passed for all 1011 named declarations.'
with open('final-index.tsv','w',encoding='utf-8') as output:
    print('Lean name','Audit.lean line','verification.txt axiom line','Transitive axioms',sep='\t',file=output)
    for key,i in sorted(names):
        print(key,i,*found[key],sep='\t',file=output)
print(len(found),'distinct declarations matched exactly.')
for a,c in counts.most_common(): print(c,a)
