"""Require one standard-axiom report per requested declaration."""
import pathlib
import re
import sys

source, log = (pathlib.Path(p).read_text(encoding="utf8") for p in sys.argv[1:])
expected = re.findall(r"^#print axioms (\S+)", source, re.M)
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
if not expected or sorted(expected) != sorted(name for name, _ in reports):
    sys.exit(f"Missing or unexpected reports: {reports!r}")
for name, axioms in reports:
    if set(map(str.strip, axioms.split(","))) != {"propext", "Classical.choice", "Quot.sound"}:
        sys.exit(f"Unexpected axiom list for {name}: {axioms}")
print(f"Verified standard axiom lists for {len(expected)} declarations.")
