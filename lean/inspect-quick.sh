#!/bin/sh
# Supplemental dependency and generated-code checks for Lean 4.36.0.
set -eu
cd "$(dirname "$0")"
lake build
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for name in algorithms exponent separation live_width; do
  lake env leanexport Results -- "ENX.Scan.Flat.Quick.$name" >"$d/$name"
done
python3 -B - "$d" <<'PY'
import sys, pathlib, re
from inspect_bounds import inspect,require
q='ENX.Scan.Flat.Quick.'
for key,needs in [
 ('algorithms','cert read_ok last_ok local_events majorant global_bound'),
 ('exponent','near beats floor_price price'),
 ('separation','nonpower odd_den short detailed'),
 ('live_width','cert')]:
    ds=inspect(sys.argv[1]+'/'+key)
    extra={'separation':' ENX.Scan.Flat.Packed.small_output',
           'live_width':' ENX.Scan.Flat.Packed.storage'}.get(key,'')
    require(ds,'ENX.Binary.Stein.loop_ok ENX.Binary.Stein.step_ok '+
      ' '.join(q+x for x in [key,'run']+needs.split())+extra,
      'Pilot.closure_of_conjecture ENX.Scan.Flat.Packed.sharp ENX.Scan.Flat.Star.algorithms')
    print(key, len(ds),'declarations and constructors inspected')
# Erased proof dependencies can still appear in the proof export.
# Check generated calls separately. This is a regression test, not a compiler proof.
p=pathlib.Path('.lake/build/ir/Results')
calls={}
for module in ['Quick','NearCost','Stein','Jump','JumpScan','Bits','Register','Cached','Precheck','Iterated','Star']:
    lines=(p/(module+'.c')).read_text().splitlines()
    for line in lines:
        m=re.search(r'^LEAN_EXPORT .*?lp_fusiblePilot_ENX_(\w+)\(.*\)\{$',line)
        if m: caller=m[1].split('___')[0]
        for target in re.findall(r'= lp_fusiblePilot_ENX_(\w+)\(',line):
            calls.setdefault(caller,set()).add(target.split('___')[0])
for src,dst in [('Binary_Stein_reduce','Binary_Stein_loop Binary_divide'),
                ('Binary_Stein_step','Binary_sub'),
                ('Scan_Flat_Quick_readPair','Binary_Stein_reduce'),
                ('Scan_Flat_Quick_last','Binary_Stein_reduce'),
                ('Scan_Flat_Quick_strictRun','Scan_Flat_Jump_untilStop'),
                ('Scan_Flat_Quick_gridRun','Scan_Flat_Jump_walk'),
                ('Scan_Flat_Quick_run','Scan_Flat_Quick_readPair Scan_Flat_Quick_choose')]:
    print(src,sorted(calls.get(src,())))
    if not set(dst.split()) <= calls.get(src,set()): raise RuntimeError(src)
pending=['Scan_Flat_Quick_run']
seen=set()
while pending:
    src=pending.pop()
    if src in seen: continue
    seen.add(src)
    pending.extend(calls.get(src,()))
bad=seen.intersection({'Binary_reduce','Binary_euclid','Scan_Flat_parse','Scan_Flat_finishRow',
                       'Scan_Flat_Quick_bound','Scan_Flat_Quick_lists','Scan_Flat_Quick_factor'})
if bad: raise RuntimeError(bad)
print('Generated direct call checks passed. Symbols reached across inspected modules:',len(seen))
PY
