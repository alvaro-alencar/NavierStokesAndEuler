"""Stage disjoint reference and solution module trees for Comparator.

The reference is a frozen, strictly checked proof snapshot, with a separately
written statement specification. Only local audit-module import paths change.
No original module, dependency, or theorem is rewritten.
"""
import json
from pathlib import Path
import re
import subprocess

BASE = "4b56cc183a0e4e1971463c4e5efa72dd42e498bc"
REFERENCE = "9ee8ad97ec771619a83cda45cea6abddc05661ac"
MODULES = {
    "EndpointOscillatory", "EndpointDyadic", "EndpointScalar",
    "EndpointReconstruction", "EndpointJet", "EndpointFiber",
    "EndpointPhysical", "EndpointPell", "EndpointPellScale",
    "EndpointResonance", "EndpointResonantPhase", "EndpointSharpness",
    "EndpointRealSharpness",
}
ROOTS = ("EndpointPhysical", "EndpointRealSharpness")
TARGETS = [
    "ProofAudit.EndpointJet.totalIntegral_endpoint_finiteJets",
    "ProofAudit.EndpointFiber.totalIntegral_endpoint_fiber",
    "ProofAudit.EndpointFiber.real_totalIntegral_endpoint_fiber",
    "ProofAudit.EndpointSharpness.no_smaller_budget_complex",
    "ProofAudit.EndpointRealSharpness.no_smaller_budget_real",
    "ProofAudit.EndpointPhysical.real_totalIntegral_endpoint_fiber_of_mass_zero",
    "ProofAudit.EndpointPhysical.physicalTotal_endpoint_fiber",
    "ProofAudit.EndpointPhysical.physicalTotal_endpoint_local",
    "ProofAudit.EndpointPhysical.compactAlias_endpoint_local",
]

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
    if name == "EndpointReference":
        root += "\n" + Path("audit/EndpointReference.lean.in").read_text(encoding="utf-8")
    root_file.write_text(root, encoding="utf-8")
    print("Staged", revision, prefix, sorted(seen))
    return prefix

challenge = stage("EndpointReference", REFERENCE)
solution = stage("EndpointSolution", "HEAD")
config = {
    "challenge_module": challenge,
    "solution_module": solution,
    "enable_nanoda": True,
    "theorem_names": TARGETS,
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
}
Path("audit/EndpointIndependent.json").write_text(
    json.dumps(config, indent=2) + "\n", encoding="utf-8"
)
