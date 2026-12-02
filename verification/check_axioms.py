"""Check every named declaration against Lean's three standard axioms."""
import re
import sys
from pathlib import Path

names = re.findall(r"^#print axioms (\S+)$", Path("Audit.lean").read_text(), re.M)
record = Path(sys.argv[1]).read_text()
audits = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", record)
assert sorted(names) == sorted(name for name, _ in audits), "audit declarations differ"
for name, axioms in audits:
    assert set(re.split(r",\s*", axioms.strip())) <= {"propext", "Quot.sound", "Classical.choice"}, name
print(f"PASS: {len(names)} declarations audited.")
