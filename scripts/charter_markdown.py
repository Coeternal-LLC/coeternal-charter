"""Synchronize the Verso paragraphs and GitHub reader with parsed Lean sentences."""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
charter = root / "Charter.lean"
source = charter.read_text()
parts = re.split(r"(?ms)^(/-!\n.*?^-/)[ \t]*$", source)
operative = re.compile(r'^[ \t]*legal_(rule|limit|fact|powers|recognition|pair|status)\b', re.M)
literal = re.compile(r'^[ \t]*legal_(?:(?:rule|limit|powers|recognition|pair|status) "([\d.]+)"|fact) "([^"\n]+\.)"')
items = re.compile(r'^  \| \w+ => "(To [^"\n]+\.)"$')


def clause_text(code, number):
    paragraphs = []
    prose = []
    for start in operative.finditer(code):
        statement = code[start.start():]
        head = literal.match(statement)
        if not head or (head[1] and head[1] != number):
            sys.exit(f"Unrecognized or misnumbered provision in {number}")
        if start[1] != "powers":
            prose.append(head[2])
            continue
        if prose:
            paragraphs.append(" ".join(prose))
            prose = []
        declaration = statement.split("\n\n", 1)[0]
        _, where, rows = declaration.partition(" where\n")
        entries = [items.fullmatch(row) for row in rows.splitlines()]
        if not where or not entries or not all(entries):
            sys.exit(f"Unrecognized power list in {number}")
        paragraphs.extend([head[2], "\n".join(
            f"{n}. {item[1]}" for n, item in enumerate(entries, 1))])
    if prose:
        paragraphs.append(" ".join(prose))
    return "\n\n".join(paragraphs)


clauses = set()
covered = 0
for i, doc in enumerate(parts):
    heading = re.match(r"(/-!\n### (\d+\.\d+) [^\n]+)", doc)
    if not heading:
        continue
    number = heading[2]
    code = parts[i + 1]
    text = clause_text(code, number)
    if not text or number in clauses:
        sys.exit(f"Missing or duplicate clause {number}")
    covered += len(operative.findall(code))
    clauses.add(number)
    parts[i] = heading[1] + "\n\n" + text + "\n-/"

if covered != len(operative.findall(source)):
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
