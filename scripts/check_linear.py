"""Compare the live Lean declarations with the Japanese assumption tables."""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
DOC = ROOT / "docs/LinearAssumptions.ja.md"
DECL = re.compile(r"^\s*(?:@\[.*?\]\s+)?(?:(private|protected|public)\s+)?(?:theorem|lemma)\s+(\S+)")
LINK = re.compile(r"^## \[Tsumugi\.Linear(?:\.\w+)*\]\(\.\./(Tsumugi/Linear\S*\.lean)\)$")


def table(rows):
    result = {}
    path = None
    for line in rows:
        if line.startswith("## "):
            m = LINK.fullmatch(line)
            path = m[1] if m else None
        if not path or not line.startswith(("| 公開 |", "| 内部 |")):
            continue
        _, access, name, before, current, axioms, _ = map(str.strip, line.split("|"))
        if current == "同左":
            current = before
        key = (path, name.strip("`"))
        if key in result or access not in {"公開", "内部"}:
            raise ValueError(f"Bad or duplicate row: {line}")
        result[key] = (access == "内部", current.strip("`"), axioms.strip("`"))
    return result


def inventory(lines):
    raw = {}
    for line in lines:
        if not line.startswith("LR!"):
            continue
        mod, name, flags, axioms = line[3:].split("|")
        path = mod.replace(".", "/") + ".lean"
        name = name.removeprefix("Tsumugi.")
        dest = raw.setdefault(path, {})
        if name in dest:
            raise ValueError(f"Duplicate Lean name in {path}: {name}")
        dest[name] = (flags or "–", axioms or "–")
    # Skip generated projections, recursor lemmas and equation theorems.
    result = {}
    for file in sorted((ROOT / "Tsumugi/Linear").rglob("*.lean")) + [ROOT / "Tsumugi/Linear.lean"]:
        path = file.relative_to(ROOT).as_posix()
        for line in file.read_text(encoding="utf-8").splitlines():
            m = DECL.match(line)
            if not m:
                continue
            short = m[2]
            matches = [n for n in raw.get(path, {}) if n == short or n.endswith("." + short)]
            if len(matches) != 1:
                raise ValueError(f"{path} cannot match {short} to exactly one declaration: {matches}")
            key = (path, matches[0])
            if key in result:
                raise ValueError(f"Repeated source theorem: {key}")
            result[key] = (m[1] == "private", *raw[path][matches[0]])
    if not result:
        raise ValueError("Empty linear algebra inventory")
    return result


def main():
    observed = inventory(Path(sys.argv[1]).read_text(encoding="utf-8").splitlines())
    wanted = table(DOC.read_text(encoding="utf-8").splitlines())
    if wanted != observed:
        for key in sorted(wanted.keys() | observed.keys()):
            if wanted.get(key) != observed.get(key):
                print(f"{key}: docs {wanted.get(key)} vs Lean {observed.get(key)}", file=sys.stderr)
        sys.exit("Review the changed statements and update docs/LinearAssumptions.ja.md")
    public = sum(not row[0] for row in observed.values())
    print(f"Linear assumptions OK: {public} public, {len(observed)-public} private, "
          f"{len(observed)} named theorems.")


if __name__ == "__main__":
    main()
