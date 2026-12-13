"""Supplemental dependency check on three single-root leanexport streams.
This does not verify proof terms. Use replay.sh for the kernel checks."""
import sys, json

def inspect(path):
    names = {0: ''}
    decl = set()
    ax = set()
    with open(path) as f:
        for line in f:
            r = json.loads(line)
            if 'in' in r:
                q = r.get('str',r.get('num'))
                stem = names[q['pre']]
                names[r['in']] = (stem+'.' if stem else '') + str(q.get('str',q.get('i')))
            if "inductive" in r:
                for group in ["types","ctors","recs"]:
                    decl.update(names[d["name"]] for d in r["inductive"][group])
            for key in ['def','thm','axiom','opaque']:
                if key in r:
                    d = r[key]
                    n = names[d['name']]
                    decl.add(n)
                    if key == 'axiom':
                        ax.add(n)
    if ax - {'propext','Classical.choice','Quot.sound'}:
        raise ValueError(ax)
    print('Axioms in export:', sorted(ax))
    return decl

def require(d, wanted, banned):
    missing = set(wanted.split()) - d
    bad = [n for n in d if n.startswith(tuple(banned.split()))]
    if missing or bad:
        raise ValueError((missing,bad))
    print('Required declarations present:',wanted)
    print('No declarations with prefixes:',banned)

run = inspect(sys.argv[1])
require(run, 'ENX.Scan.Flat.run ENX.Scan.Flat.advance ENX.Scan.Flat.add ENX.Scan.Flat.chase ENX.Scan.Flat.read ENX.Scan.takeBit ENX.Scan.residue',
        'ENX.Scan.R ENX.Scan.Pack ENX.Scan.scan ENX.Ord ENX.Rank Pilot. Rat.')
rules = inspect(sys.argv[2])
require(rules,'ENX.Search.Run ENX.Search.Run.start ENX.Search.Run.exactL ENX.Search.Run.exactR ENX.Search.Run.more ENX.Search.query ENX.Search.reset ENX.Search.update ENX.Scan.meets',
        'ENX.Ord ENX.Scan.strict ENX.Scan.weak ENX.Scan.Best ENX.Scan.Flat ENX.Rank Pilot.')
bound = inspect(sys.argv[3])
require(bound, 'ENX.Search.strict_calls ENX.Search.strict_halts ENX.Search.Run ENX.Search.Run.bill ENX.Search.Run.precision ENX.Search.second_cap ENX.Pay.sequence ENX.Ord.H ENX.Ord.suffix ENX.Ord.visit ENX.Rank.profile',
        'ENX.Ord.charge ENX.inverse_gap_upper ENX.Search.memo_calls ENX.Scan.Flat Pilot.closure_of_conjecture')
