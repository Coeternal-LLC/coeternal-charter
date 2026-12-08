"""Render the literate charter as Markdown for GitHub's repository browser."""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
source = (root / "Charter.lean").read_text()
blocks = []
for part in re.split(r"(?ms)^(/-!\n.*?^-/)[ \t]*$", source):
    if part.startswith("/-!\n"):
        blocks.append(part[3:-2].strip())
        continue
    lines = [line for line in part.splitlines()
             if not line.startswith(("import ", "namespace ", "open ", "end "))]
    code = "\n".join(lines).strip()
    if code:
        blocks.append(f"```lean\n{code}\n```")
rendered = "<!-- Generated from Charter.lean -->\n\n" + "\n\n".join(blocks) + "\n"
target = root / "CHARTER.md"
if sys.argv[1:] == ["--check"]:
    sys.exit(0 if target.read_text() == rendered else "Regenerate CHARTER.md from Charter.lean")
target.write_text(rendered)
