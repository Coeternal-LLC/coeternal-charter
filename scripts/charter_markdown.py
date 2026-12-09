"""Synchronize the Verso paragraphs and GitHub reader with parsed Lean sentences."""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
charter = root / "Charter.lean"
source = charter.read_text()
parts = re.split(r"(?ms)^(/-!\n.*?^-/)[ \t]*$", source)
sentence = re.compile(r'^\s*legal_(?:(?:rule|limit) "([\d.]+)"|fact) "([^"\n]+\.)"', re.M)
clauses = set()
covered = 0
for i, doc in enumerate(parts):
    heading = re.match(r"(/-!\n### (\d+\.\d+) [^\n]+)", doc)
    if not heading:
        continue
    number = heading[2]
    rows = sentence.findall(parts[i + 1])
    if not rows or number in clauses or any(c and c != number for c, _ in rows):
        sys.exit(f"Missing, duplicate or misnumbered clause {number}")
    covered += len(rows)
    clauses.add(number)
    parts[i] = heading[1] + "\n\n" + " ".join(text for _, text in rows) + "\n-/"

if covered != len(sentence.findall(source)):
    sys.exit("An operative sentence is outside a numbered clause")

blocks = []
for part in parts:
    if part.startswith("/-!\n"):
        blocks.append(part[3:-2].strip())
    else:
        code = "\n".join(line for line in part.splitlines()
                         if not line.startswith(("import ", "namespace ", "open ", "end "))).strip()
        if code:
            blocks.append("<details><summary>Lean definitions</summary>\n\n```lean\n" + code + "\n```\n\n</details>")
files = {charter: "".join(parts), root / "CHARTER.md":
         "<!-- Generated from Charter.lean -->\n\n" + "\n\n".join(blocks) + "\n"}
for file, expected in files.items():
    if file.read_text() != expected:
        if sys.argv[1:] == ["--check"]:
            sys.exit(f"Regenerate {file.name} with python3 scripts/charter_markdown.py")
        file.write_text(expected)
