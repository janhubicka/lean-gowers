"""Check that every production Lean file is imported by the public entry point."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
files = [root / "Gowers.lean", *sorted((root / "Gowers").rglob("*.lean"))]
modules = {str(p.relative_to(root).with_suffix("")).replace("/", "."): p for p in files}
seen = set()
active = set()


def visit(name):
    if name in active:
        raise SystemExit(f"Import cycle at {name}")
    if name in seen:
        return
    if name not in modules:
        raise SystemExit(f"Missing local module {name}")
    active.add(name)
    for dep in re.findall(r"^import\s+(Gowers(?:\.[\w.]+)?)\s*$",
                          modules[name].read_text(), re.MULTILINE):
        visit(dep)
    active.remove(name)
    seen.add(name)


visit("Gowers")
missing = modules.keys() - seen
if missing:
    raise SystemExit(f"Unreachable modules: {sorted(missing)}")
print(f"All {len(seen)} production modules are reachable.")
