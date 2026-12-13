"""Inspect direct calls among ENX declarations in Lean's generated C.
A regression test for erasure, not a correctness proof or timing model.
In particular the two specification functions desired and size call next
and ceiling. They must not be reachable from the public query functions.
"""
import pathlib, re, sys

def norm(name):
    return re.sub(r'^l(?:p_fusiblePilot)?_', '',name)

graph={}
for f in pathlib.Path(sys.argv[1]).glob("*.c"):
    depth=0
    for line in f.read_text().splitlines():
        if not depth:
            m=re.match(r'^LEAN_EXPORT [^ ]+ (l\w+)\([^;]*\)\{',line)
            if not m: continue
            caller=norm(m[1])
            graph[caller]=set()
        else:
            graph[caller].update(norm(v) for v in re.findall(r'\b(l(?:p_fusiblePilot)?_(?:ENX|Pilot|Rat)_\w+)\(',line))
        depth+=line.count('{')-line.count('}')
    assert not depth, f

flat="ENX_Scan_Flat_"
for root in ['query','accepts','Counted_execute']:
    seen=set()
    stack=[flat+root]
    while stack:
        n=stack.pop()
        if n in seen: continue
        seen.add(n)
        if n not in graph: raise ValueError(('unresolved',n))
        stack.extend(graph[n])
    names={n.split('___')[0] for n in seen}
    print(root,'reaches',len(names),'named functions')
    print(*sorted(names))
    required={flat+x for x in ['parse','ask','drive','emit','add','read','chase','init','finishRow']}
    required.update('ENX_Binary_'+x for x in ['reduce','divide','euclid','sub'])
    if root=='query':
        required.update(flat+x for x in ['lastRow','done','update'])
    banned={flat+x for x in ['size','desired','next','ceiling','grid','run','currentRow']}
    if root=='Counted_execute':
        required={flat+x for x in ['parse','emit','seek','fetch','write','finishRow']}
        required.update(flat+'Counted_'+x for x in ['solve','scanTo','tick','untilStop','append','follow','start'])
        required.update('ENX_Binary_'+x for x in ['reduce','divide','euclid','sub'])
        banned.update(flat+x for x in ['bitCost','passes','visits','cost','drive','query','add','read','meter','chase','reads','writes','stepReads','addReads','chaseReads'])
    bad={n for n in names if not n.startswith((flat,'ENX_Binary_'))} | (names & banned)
    if bad or required-names: raise ValueError(('unexpected',bad,'missing',required-names))
    print('No direct path to a specification function or a reference answer.')

# In strict mode next-digit generation must continue from a saved
# frame. The reference scanTo appears in the invariant only.
def reachable(root):
    seen=set()
    stack=[flat+'Counted_'+root]
    while stack:
        n=stack.pop()
        if n not in seen:
            seen.add(n)
            stack.extend(graph[n])
    return {n.split('___')[0] for n in seen}

strict=reachable('strictRun')
assert flat+'Counted_scanTo' not in strict
assert flat+'Counted_tick' in strict
assert flat+'Counted_first' in strict
print('Strict driver reaches first and tick without scanTo.')
