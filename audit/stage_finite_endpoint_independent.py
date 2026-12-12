"""Stage disjoint reference and solution module trees for Comparator.

The reference is a frozen, strictly checked proof snapshot, with a separately
written statement specification. Only local audit-module import paths change.
No original module, dependency, or theorem is rewritten.
"""
import json
from pathlib import Path
import re
import subprocess
import sys

BASE = "4b56cc183a0e4e1971463c4e5efa72dd42e498bc"
REFERENCE = "1cfafacab18bc41d96f8da65d28e25fd615297dc"
MODULES = {
    "EndpointOscillatory", "EndpointDyadic", "EndpointScalar",
    "EndpointFiniteLine", "EndpointFiniteCoefficient", "EndpointFiniteScalar",
    "EndpointReconstruction", "EndpointJet", "FiniteReconstructionBridge",
    "FiniteJointEndpoint", "EndpointFiber", "FiniteFiberEndpoint",
    "FiniteRealFiberEndpoint", "EndpointPhysical", "FiniteCentering",
    "FiniteMassIdentity", "FinitePhysical", "FinitePhysicalLocal",
}
ROOTS = ("FinitePhysicalLocal",)
GROUPS = {
    "scalar": {"EndpointFiniteLine": 3, "EndpointFiniteCoefficient": 13,
               "EndpointFiniteScalar": 20, "FiniteReconstructionBridge": 11},
    "joint": {"FiniteJointEndpoint": 12, "FiniteFiberEndpoint": 13,
              "FiniteRealFiberEndpoint": 4},
    "physical": {"FiniteCentering": 13, "FiniteMassIdentity": 5,
                 "FinitePhysical": 10, "FinitePhysicalLocal": 8},
}
assert len(sys.argv) == 2 and sys.argv[1] in GROUPS
GROUP = sys.argv[1]

def git(*args):
    return subprocess.check_output(["git", *args])

# The solution and reference must both retain the original trust base.
subprocess.run(["git", "merge-base", "--is-ancestor", REFERENCE, "HEAD"], check=True)
for rev in (REFERENCE, "HEAD"):
    subprocess.run(
        ["git", "diff", "--exit-code", BASE, rev, "--", "NavierStokes",
         "NavierStokes.lean", "Euler", "Euler.lean", "ComparatorChallenges",
         "lakefile.toml", "lake-manifest.json", "lean-toolchain"],
        check=True,
    )

def names_at(rev, module):
    source = git("show", rev + ":audit/" + module + ".lean").decode("utf-8")
    return re.findall(r"(?m)^#print axioms ([\w.]+)[ \t]*$", source)

# Freeze the complete target inventory from the successful strict snapshot.
# A removed, added or renamed audit entry in HEAD fails rather than shrinking
# the independent check. Every group is checked against the full inventory.
inventory = {}
for group, entries in GROUPS.items():
    targets = []
    for module, count in entries.items():
        names = names_at(REFERENCE, module)
        assert len(names) == count and len(set(names)) == count, (module, names)
        assert names_at("HEAD", module) == names, module
        targets.extend(names)
    inventory[group] = targets
all_targets = [n for names in inventory.values() for n in names]
assert len(all_targets) == len(set(all_targets)) == 112
TARGETS = inventory[GROUP]
print("Independent target group:", GROUP, len(TARGETS), TARGETS)

def stage(name, revision):
    prefix = "NavierStokes.Research." + name
    directory = Path(prefix.replace(".", "/"))
    root_file = directory.with_suffix(".lean")
    assert not directory.exists() and not root_file.exists()
    directory.mkdir(parents=True)
    pending = list(ROOTS)
    seen = set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        assert module in MODULES, module
        seen.add(module)
        path = Path("audit") / (module + ".lean")
        source = git("show", revision + ":" + str(path)).decode("utf-8")
        # All local dependencies must be in this tree; no cross-imports.
        def rewrite(match):
            dep = match.group(1)
            assert dep in MODULES, dep
            pending.append(dep)
            return "import " + prefix + "." + dep
        relocated = re.sub(r"(?m)^import audit\.(\w+)[ \t]*$", rewrite, source)
        assert not re.search(r"(?m)^import\s+audit\.", relocated), module
        assert not re.search(r"(?m)^import\s+NavierStokes\.Research", source), module
        (directory / (module + ".lean")).write_text(relocated, encoding="utf-8")
    assert seen == MODULES, (MODULES - seen, seen - MODULES)
    root = "".join("import " + prefix + "." + m + "\n" for m in ROOTS)
    if name == "FiniteEndpointReference":
        root += "\n" + Path("audit/FiniteEndpointReference.lean.in").read_text(encoding="utf-8")
    root_file.write_text(root, encoding="utf-8")
    print("Staged", revision, prefix, sorted(seen))
    return prefix

challenge = stage("FiniteEndpointReference", REFERENCE)
solution = stage("FiniteEndpointSolution", "HEAD")
config = {
    "challenge_module": challenge,
    "solution_module": solution,
    "enable_nanoda": True,
    "theorem_names": TARGETS,
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
}
Path("audit/FiniteEndpointIndependent.json").write_text(
    json.dumps(config, indent=2) + "\n", encoding="utf-8"
)
