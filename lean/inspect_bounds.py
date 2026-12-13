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

if __name__ == '__main__':
    fast = inspect(sys.argv[1])
    require(fast, 'ENX.Ord.fast ENX.Ord.down ENX.Ord.wf ENX.Ord.iter',
            'Pilot. ENX.Ord.H ENX.Ord.F ENX.Scan. ENX.Rank. ENX.Cuts. ENX.largest_gap')
    gap = inspect(sys.argv[2])
    require(gap, 'ENX.largest_gap_upper ENX.largest_gap ENX.Ord.fast_eq ENX.Ord.H ENX.hardy_upper ENX.Rank.profile ENX.Ord.charge ENX.Ord.visit ENX.integer_chain ENX.next_spec Pilot.modelClosure',
            'ENX.Cuts. ENX.Scan. Pilot.closure_of_conjecture')
    
    if len(sys.argv)>3:
        lower=inspect(sys.argv[3])
        require(lower,'ENX.inverse_gap_lower ENX.Stretch.height_lower ENX.Stretch.fast_lower ENX.Stretch.towers ENX.Stretch.first ENX.Stretch.Rich.build ENX.Stretch.many ENX.Stretch.Copy.child ENX.Stretch.shrinkWide ENX.Stretch.Funded.lim ENX.Stretch.spend ENX.Stretch.wall_double ENX.Stretch.double_edge ENX.Ord.fast_eq ENX.Ord.H_mono ENX.spacing ENX.integerPoint ENX.Ord.diagonal ENX.Ord.fast Pilot.modelClosure',
                'ENX.Rank. ENX.Cuts. ENX.Scan. ENX.Ord.charge ENX.hardy_upper ENX.inverse_gap_upper ENX.largest_gap_upper ENX.integer_chain Pilot.closure_of_conjecture')
