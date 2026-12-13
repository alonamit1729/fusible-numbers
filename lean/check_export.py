"""Extra structural audit for lean4export 3.1.0. Not a proof checker.

Run on the export with Pilot.conjecture71 as sole root. Read names and
expression references directly, separately from the Lean #print commands.
"""
import sys
import json
from pathlib import Path


def require(test, message):
    if not test:
        raise SystemExit("Export audit failed: " + message)


def audit(path):
    names = {0: ""}
    axioms = set()
    theorems = {}
    direct_types = {}
    target = "Pilot.Conjecture71"
    root = "Pilot.conjecture71"
    with Path(path).open(encoding="utf8") as records:
        meta = json.loads(next(records))["meta"]
        require(meta["format"]["version"] == "3.1.0", "unexpected format")
        require(meta["lean"]["version"] == "4.36.0", "unexpected Lean")
        for line in records:
            record = json.loads(line)
            if "in" in record:
                part = record.get("str", record.get("num"))
                parent = names[part["pre"]]
                leaf = str(part.get("str", part.get("i")))
                names[record["in"]] = parent + "." + leaf if parent else leaf
            elif "const" in record:
                c = record["const"]
                if not c["us"] and names[c["name"]] == target:
                    direct_types[record["ie"]] = target
            elif "axiom" in record:
                ax = record["axiom"]
                require(not ax["isUnsafe"], "unsafe axiom")
                axioms.add(names[ax["name"]])
            elif "thm" in record:
                th = record["thm"]
                theorems[names[th["name"]]] = th
    require(axioms == {"propext", "Quot.sound", "Classical.choice"}, str(axioms))
    require(root in theorems, "missing final theorem")
    require(not theorems[root]["levelParams"], "universe parameters")
    require(direct_types.get(theorems[root]["type"]) == target, "wrong or conditional type")
    expected = {"Pilot." + x for x in (
        "modelClosure", "modelObstruction", "Exchange.chooseMinimal",
        "Digit.cutoff", "Digit.projection", "Digit.Projection.transfer",
        "Digit.Projection.start", "Digit.Descent.step", "Digit.Descent.terminal",
        "Digit.Descent.impossible", "model_prescribed", "conjecture_of_closure")}
    require(expected <= theorems.keys(), "missing " + str(expected - theorems.keys()))
    excluded = {"Pilot." + x for x in (
        "closure_of_conjecture", "conjecture_iff_closure", "projected_failure",
        "obstruction_of_failure", "conjecture_iff_model")}
    require(not excluded.intersection(theorems), "unexpected converse or failure reduction")
    print("Direct theorem type in single-root export:", root, ":", target)
    print("Exported axioms:", ", ".join(sorted(axioms)))
    print("All 12 expected proof milestones present. Five reverse or failure reductions absent.")


if __name__ == "__main__":
    audit(sys.argv[1])
